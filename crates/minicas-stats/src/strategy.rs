//! Changes to an expression that the statistics of a batch suggest.
use crate::batch::Batch;
use crate::block::{BlockEvaluator, Pass};
use crate::fit::fittable;
use crate::float::Float;
use crate::moments::Moments;
use crate::program::{ErrorKind, Op, Program};
use crate::stats::{Distinct, ExprStats, Loss, NodeStats};
use crate::trace::BatchTrace;
use minicas_core::ast::{Binary, BinaryOp, CmpOp, Node, NodeId, Piecewise};
use minicas_core::{Path, TyValue};

/// An error from a function that uses the statistics of an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, thiserror::Error)]
pub enum StrategyError {
    /// The statistics were collected from a different expression.
    #[error("the statistics were collected from a different expression")]
    StaleStatistics,
    /// The batch has no targets.
    #[error("the batch has no targets")]
    NoTargets,
}

/// The reason for a [Proposal], and its effect on the loss.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum ProposalKind {
    /// An offset and a scale of a subexpression. See
    /// [affine_corrections].
    AffineCorrection {
        /// The predicted decrease of the mean squared-error loss. The
        /// prediction is to first order.
        predicted_gain: f64,
    },
    /// The subexpression had the same value for each sample, within the
    /// rounding error of its evaluation. The proposal keeps the value of
    /// the expression for each sample, within that rounding error.
    ConstantValue,
    /// No sample selected some branches of the piecewise function. The
    /// proposal keeps the value of the expression for each sample.
    UnreachedBranch,
    /// Each sample selected the same operand of `min` or `max`. The
    /// proposal keeps the value of the expression for each sample.
    SingleOperand,
    /// A different constant in a comparison. See [tune_thresholds].
    Threshold {
        /// The measured decrease of the mean loss, for the loss function
        /// given to [tune_thresholds].
        gain: f64,
    },
    /// A dependence of a subexpression on a different variable or
    /// subexpression. See [dependences](crate::dependences).
    Dependence {
        /// The predicted decrease of the mean squared-error loss. The
        /// prediction is to first order.
        predicted_gain: f64,
    },
}

/// A change to one subexpression. A function of this module returns
/// proposals and does not change the expression. Apply a proposal with
/// [Proposal::apply].
///
/// The proposal names the subexpression by its path. A path stays valid
/// when a different subexpression is replaced. Get the identifier of the
/// subexpression with [NodeIndex::id_at](minicas_core::ast::NodeIndex::id_at).
#[derive(Debug, Clone, PartialEq)]
pub struct Proposal {
    /// The path of the subexpression to replace.
    pub path: Path,
    /// The new subexpression.
    pub replacement: Node,
    /// The reason for the proposal, and its effect on the loss.
    pub kind: ProposalKind,
}

impl Proposal {
    /// Returns the expression with the subexpression replaced, or `None`
    /// if the expression has no subexpression at the path.
    ///
    /// Each proposal is for the expression of the statistics. After one
    /// proposal is applied, the statistics are stale, and the gain of
    /// each other proposal is not valid. A second proposal can still be
    /// applied if its subexpression is not inside the first one and does
    /// not contain it. The proposals of one call to [prune] have this
    /// property.
    pub fn apply(&self, expr: &Node) -> Option<Node> {
        let mut expr = expr.clone();
        *expr.get_mut(self.path.iter())? = self.replacement.clone();
        Some(expr)
    }

    /// Returns the decrease of the mean loss that the proposal predicts
    /// or measures. Returns `None` for a proposal that keeps the value of
    /// the expression for each sample.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{
    /// #     Batch, BatchTrace, ExprStats, Loss, PruneOptions, prune, tune_thresholds,
    /// # };
    /// let n: Node = "{0 if x < 0; otherwise 10}".parse().unwrap();
    /// let batch = Batch::new([("x", vec![-1.0, 1.0, 3.0])])
    ///     .unwrap()
    ///     .with_targets(vec![0.0, 0.0, 10.0])
    ///     .unwrap();
    /// let trace = BatchTrace::collect(&n, &batch);
    /// let tuned = tune_thresholds(&trace, Loss::SquaredError).unwrap();
    /// assert!(tuned[0].gain().unwrap() > 0.0);
    ///
    /// let n: Node = "min(x, 100)".parse().unwrap();
    /// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
    /// assert_eq!(prune(&n, &stats, &PruneOptions::default()).unwrap()[0].gain(), None);
    /// ```
    pub fn gain(&self) -> Option<f64> {
        match self.kind {
            ProposalKind::AffineCorrection { predicted_gain }
            | ProposalKind::Dependence { predicted_gain } => Some(predicted_gain),
            ProposalKind::Threshold { gain } => Some(gain),
            ProposalKind::ConstantValue
            | ProposalKind::UnreachedBranch
            | ProposalKind::SingleOperand => None,
        }
    }
}

/// Returns true if the subexpression at `inner` is inside the
/// subexpression at `outer`, and is not the same subexpression.
fn is_inside(inner: &Path, outer: &Path) -> bool {
    inner.iter().count() > outer.iter().count()
        && inner.iter().zip(outer.iter()).all(|(a, b)| a == b)
}

/// Returns an error if the statistics are not for the expression.
fn check(expr: &Node, stats: &ExprStats) -> Result<(), StrategyError> {
    stats
        .describes(expr)
        .then_some(())
        .ok_or(StrategyError::StaleStatistics)
}

/// Returns a constant with the exact value of the float, or `None` if the
/// float is not finite.
pub(crate) fn constant(x: f64) -> Option<Node> {
    TyValue::try_from(x).ok().map(Node::constant)
}

/// A node and the predicted decrease of the mean loss from the best change
/// to it. [rank_blame] and [curvature_blame] use different changes.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Blame {
    /// The identifier of the node.
    pub id: NodeId,
    /// The predicted decrease of the mean squared-error loss.
    pub predicted_gain: f64,
}

/// Ranks the nodes by how much of the error a change to the node can
/// remove. The largest predicted gain is first.
///
/// The gain of a node comes from [NodeStats::affine_fit]: the first-order
/// effect of the best offset and scale of the node. A node with a large
/// gain is a good place for a different subexpression. A node with no
/// sensitivity is not in the list.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, rank_blame};
/// // The target is x + 2y, so the error comes from the term `y`.
/// let n: Node = "x + y".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, -2.0, 3.0, 0.5]), ("y", vec![2.0, 1.0, -1.0, 4.0])])
///     .unwrap()
///     .with_targets(vec![5.0, 0.0, 1.0, 8.5])
///     .unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let blame = rank_blame(&stats);
/// assert_eq!(blame[0].id, stats.index().id_at([1]).unwrap());
/// ```
pub fn rank_blame(stats: &ExprStats) -> Vec<Blame> {
    let samples = stats.residual_count() as f64;
    let mut blame: Vec<Blame> = stats
        .iter()
        .filter_map(|(id, node)| {
            node.affine_fit().map(|fit| Blame {
                id,
                // The loss is half of the square of the residual.
                predicted_gain: Loss::SquaredError.value(1.0) * fit.gain / samples,
            })
        })
        .collect();
    blame.sort_by(|a, b| b.predicted_gain.total_cmp(&a.predicted_gain));
    blame
}

/// Ranks the nodes by how much of the error a square of the value of the
/// node can remove, after the best offset and scale. The largest predicted
/// gain is first.
///
/// The gain of a node comes from [QuadraticFit::curvature_gain] of
/// [NodeStats::quadratic_fit], with the scale of [rank_blame]. Use this
/// ranking after a fit of the constants. There, [rank_blame] gives zero to
/// a node whose parent has an offset and a scale, such as `x` in `2 * (x +
/// 1)`. A node with a large curvature gain has a value of the wrong shape,
/// so it is a good place for a different subexpression. A node with no
/// sensitivity is not in the list.
///
/// [QuadraticFit::curvature_gain]: crate::QuadraticFit::curvature_gain
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, curvature_blame};
/// // The target is x^2 + y. The error is a function of `x` that an
/// // offset and a scale of `x` do not remove.
/// let n: Node = "x + y".parse().unwrap();
/// let batch = Batch::new([
///     ("x", vec![-2.0, -2.0, 0.0, 0.0, 2.0, 2.0]),
///     ("y", vec![1.0, 3.0, 1.0, 3.0, 1.0, 3.0]),
/// ])
/// .unwrap()
/// .with_targets(vec![5.0, 7.0, 1.0, 3.0, 5.0, 7.0])
/// .unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let blame = curvature_blame(&stats);
/// assert_eq!(blame[0].id, stats.index().id_at([0]).unwrap());
/// ```
pub fn curvature_blame(stats: &ExprStats) -> Vec<Blame> {
    let samples = stats.residual_count() as f64;
    let mut blame: Vec<Blame> = stats
        .iter()
        .filter_map(|(id, node)| {
            node.quadratic_fit().map(|fit| Blame {
                id,
                // The loss is half of the square of the residual.
                predicted_gain: Loss::SquaredError.value(1.0) * fit.curvature_gain / samples,
            })
        })
        .collect();
    blame.sort_by(|a, b| b.predicted_gain.total_cmp(&a.predicted_gain));
    blame
}

/// Returns a proposal for each node where an offset and a scale decrease
/// the squared error. The largest predicted gain is first.
///
/// The proposal replaces the node `v` with `offset + (1 + scale) * v`. For
/// a constant, the proposal is a new constant. The prediction is to first
/// order, so the real gain can be smaller. Collect new statistics after a
/// proposal is applied.
///
/// `min_gain` is the smallest predicted decrease of the mean loss for a
/// proposal.
///
/// # Errors
///
/// Returns [StrategyError::StaleStatistics] if the statistics were not
/// collected from `expr`.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, affine_corrections};
/// // The target is 3x + 1.
/// let n: Node = "x".parse().unwrap();
/// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0])])
///     .unwrap()
///     .with_targets(vec![1.0, 4.0, 7.0])
///     .unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let proposals = affine_corrections(&n, &stats, 1e-9).unwrap();
/// assert_eq!(proposals[0].apply(&n), Some("1 + 3 * x".parse().unwrap()));
/// ```
pub fn affine_corrections(
    expr: &Node,
    stats: &ExprStats,
    min_gain: f64,
) -> Result<Vec<Proposal>, StrategyError> {
    check(expr, stats)?;
    let index = stats.index();
    Ok(rank_blame(stats)
        .into_iter()
        .filter(|blame| blame.predicted_gain >= min_gain && blame.predicted_gain > 0.0)
        .filter_map(|blame| {
            let node = index.node(expr, blame.id)?;
            let fit = stats.node(blame.id)?.affine_fit()?;
            let replacement = match node.as_const().and_then(|c| c.value().to_f64()) {
                // The value of a constant does not change, so the fit has
                // no scale.
                Some(value) => constant(value + fit.offset)?,
                None if fit.scale == 0.0 => node.clone() + constant(fit.offset)?,
                None => constant(fit.offset)? + constant(1.0 + fit.scale)? * node.clone(),
            };
            Some(Proposal {
                path: index.path(blame.id)?.clone(),
                replacement,
                kind: ProposalKind::AffineCorrection {
                    predicted_gain: blame.predicted_gain,
                },
            })
        })
        .collect())
}

/// The value of the constant that [prune] gives to a subexpression that
/// had one value for each sample. See [PruneOptions::constants].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ConstantForm {
    /// The exact value of the float that the subexpression had.
    #[default]
    Float,
    /// The fraction with a small denominator that is equal to the float
    /// within the rounding error of the subexpression, if there is one. If
    /// not, the exact value of the float.
    ///
    /// The evaluation of `x / (3 * x)` gives the float nearest to 1/3.
    /// With this form, the constant is 1/3.
    ///
    /// The fraction is a guess. The rounding error is the estimate of
    /// [NodeStats::rounding_error], with a lower limit of 4 units in the
    /// last place and an upper limit of 1e-12 of the value. A float that
    /// is not the result of a rounding error is near such a fraction by
    /// chance about one time in 10^6 for a denominator limit of 1000.
    SimplestFraction {
        /// The largest denominator of the fraction.
        max_denominator: u32,
    },
}

/// The options of [prune].
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ConstantForm, ExprStats, Loss, PruneOptions, prune};
/// let third = "1 / 3".parse::<Node>().unwrap().finite_eval(&()).unwrap();
/// let n: Node = "x / (3 * x) + x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0, 5.0])]).unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let options = PruneOptions {
///     constants: ConstantForm::SimplestFraction { max_denominator: 1000 },
/// };
/// let proposals = prune(&n, &stats, &options).unwrap();
/// assert_eq!(proposals[0].apply(&n), Some(Node::constant(third) + Node::var("x")));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct PruneOptions {
    /// The value of the constant for a subexpression that had one value
    /// for each sample. The default is [ConstantForm::Float].
    pub constants: ConstantForm,
}

/// Returns the fraction with the smallest denominator that differs from
/// `x` by at most `tolerance`, or `None` if its denominator is larger than
/// `max_denominator`. The fraction is a convergent of the continued
/// fraction of `x`.
pub(crate) fn simplest_fraction(x: f64, tolerance: f64, max_denominator: u32) -> Option<TyValue> {
    // A float with a larger magnitude is an integer, and its exact value
    // is the simplest fraction.
    if !x.is_finite() || x.abs() >= 2f64.powi(53) {
        return None;
    }
    let magnitude = x.abs();
    // The convergents h/k of the continued fraction. Each step is the
    // state: the two last convergents and the number that remains.
    let start = ((0i64, 1i64), (1i64, 0i64), magnitude);
    std::iter::successors(Some(start), |&((h0, k0), (h1, k1), rest)| {
        let fraction = rest - rest.floor();
        // The cast is exact: the floor of the number is an integer below
        // 2^53 for the first step, and below the denominator limit times
        // itself after it.
        let a = rest.floor() as i64;
        let next = (
            a.checked_mul(h1)?.checked_add(h0)?,
            a.checked_mul(k1)?.checked_add(k0)?,
        );
        (fraction > 0.0 || next != (h1, k1)).then_some(((h1, k1), next, 1.0 / fraction))
    })
    .skip(1)
    .map(|(_, convergent, _)| convergent)
    .take_while(|(_, k)| *k <= i64::from(max_denominator))
    .find(|(h, k)| (*h as f64 / *k as f64 - magnitude).abs() <= tolerance)
    .and_then(|(h, k)| {
        let h = if x < 0.0 { -h } else { h };
        // The division of two integer constants has no error, because the
        // denominator is not zero.
        Node::from(Binary::div(h, k)).finite_eval(&()).ok()
    })
}

/// The largest spread of the values of a subexpression, relative to their
/// magnitude, that [prune] accepts as one value. The rounding error of the
/// subexpression gives a larger limit, up to [MAX_RELATIVE_SPREAD].
const MIN_RELATIVE_SPREAD: f64 = 16.0 * f64::EPSILON;

/// The upper limit of the spread of the values of a subexpression,
/// relative to their magnitude, that [prune] accepts as one value.
const MAX_RELATIVE_SPREAD: f64 = 1e-12;

/// Returns the value of a subexpression that had one value for each
/// sample, within the rounding error of its evaluation.
///
/// The values of the samples have a spread if the inputs or the operations
/// round differently for each sample. For example, `pow(x, 2) + pow(y, 2)`
/// gives a value near 1 for each unit vector `(x, y)`. The values are one
/// value if their spread, relative to their largest magnitude, is at most
/// twice the estimate of [NodeStats::rounding_error], with a lower limit of
/// [MIN_RELATIVE_SPREAD] and an upper limit of [MAX_RELATIVE_SPREAD]. The
/// lower limit covers the rounding error of the inputs, which the estimate
/// does not include. The value is the mean.
fn single_value(node: &NodeStats) -> Option<f64> {
    match node.distinct() {
        Distinct::One(value) => Some(value),
        Distinct::None => None,
        Distinct::Many => {
            let values = node.values();
            let (min, max) = (values.min()?, values.max()?);
            let limit = (2.0 * node.rounding_error().max().unwrap_or(0.0))
                .clamp(MIN_RELATIVE_SPREAD, MAX_RELATIVE_SPREAD);
            (max - min <= limit * min.abs().max(max.abs()))
                .then(|| values.mean())
                .flatten()
        }
    }
}

/// Returns the constant for a subexpression that had the value `x` for
/// each sample. `node` holds the statistics of the subexpression.
fn constant_value(x: f64, node: &NodeStats, form: ConstantForm) -> Option<Node> {
    let fraction = match form {
        ConstantForm::Float => None,
        ConstantForm::SimplestFraction { max_denominator } => {
            let relative = node
                .rounding_error()
                .max()
                .unwrap_or(0.0)
                .clamp(4.0 * f64::EPSILON, 1e-12);
            simplest_fraction(x, relative * x.abs(), max_denominator)
        }
    };
    fraction.map(Node::constant).or_else(|| constant(x))
}

/// Returns the proposal for a node that the batch shows to be redundant,
/// if there is one.
fn prune_node(
    expr: &Node,
    stats: &ExprStats,
    id: NodeId,
    node: &NodeStats,
    options: &PruneOptions,
) -> Option<Proposal> {
    if node.reached() == 0 || node.error_count() > 0 {
        return None;
    }
    let subexpression = stats.index().node(expr, id)?;
    let (replacement, kind) = match (subexpression, single_value(node)) {
        (Node::Const(_) | Node::Var(_), _) => return None,
        // An embedding keeps one entry for each variant, also for a
        // variant that no sample selects. Its entries can get proposals.
        (Node::Embed(_), _) => return None,
        (_, Some(value)) => (
            constant_value(value, node, options.constants)?,
            ProposalKind::ConstantValue,
        ),
        (Node::Binary(b), _) if matches!(b.op(), BinaryOp::Min | BinaryOp::Max) => {
            match node.selection() {
                [_, 0] => (b.lhs().clone(), ProposalKind::SingleOperand),
                [0, _] => (b.rhs().clone(), ProposalKind::SingleOperand),
                _ => return None,
            }
        }
        (Node::Piecewise(p), _) => {
            let (otherwise_count, branch_counts) = node.selection().split_last()?;
            let used: Vec<&(Node, Node)> = p
                .iter_branches()
                .zip(branch_counts)
                .filter(|(_, count)| **count > 0)
                .map(|(branch, _)| branch)
                .collect();
            let replacement = match (used.as_slice(), otherwise_count) {
                ([], _) => p.else_branch().clone(),
                // Each sample selects the same branch.
                ([(body, _)], 0) => body.clone(),
                _ if used.len() == branch_counts.len() => return None,
                _ => Piecewise::new(used.into_iter().cloned().collect(), p.else_branch().clone())
                    .into(),
            };
            (replacement, ProposalKind::UnreachedBranch)
        }
        _ => return None,
    };
    Some(Proposal {
        path: stats.index().path(id)?.clone(),
        replacement,
        kind,
    })
}

/// Returns a proposal for each subexpression that the batch shows to be
/// redundant:
///
/// - a subexpression that had the same real value for each sample becomes
///   a constant. The values can differ by the rounding error of the
///   evaluation, and then the constant is their mean.
///   [PruneOptions::constants] selects the value of the constant: the
///   exact value of that float, or a fraction near it,
/// - a `min` or `max` that selected the same operand for each sample
///   becomes that operand,
/// - a piecewise function loses the branches that no sample selected. If
///   each sample selected the same branch or the otherwise value, the
///   piecewise function becomes that subexpression. If not, it keeps its
///   otherwise value.
///
/// An embedding gets no proposal, because its table must keep one entry for
/// each variant. A batch that does not have each variant does not show
/// that an entry is redundant.
///
/// Each proposal keeps the value of the expression for each sample of the
/// batch, within the rounding error of the evaluation. It can change the value for other inputs, so the batch must
/// cover the inputs that the expression is used for. A node with an error
/// for a sample gets no proposal. A subexpression of a node with a
/// proposal gets no proposal.
///
/// # Errors
///
/// Returns [StrategyError::StaleStatistics] if the statistics were not
/// collected from `expr`.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, PruneOptions, prune};
/// let n: Node = "{0 - x if x < 0; otherwise x} + min(x, 100)".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])]).unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let pruned = prune(&n, &stats, &PruneOptions::default())
///     .unwrap()
///     .iter()
///     .try_fold(n.clone(), |n, proposal| proposal.apply(&n));
/// assert_eq!(pruned, Some("x + x".parse().unwrap()));
/// ```
pub fn prune(
    expr: &Node,
    stats: &ExprStats,
    options: &PruneOptions,
) -> Result<Vec<Proposal>, StrategyError> {
    check(expr, stats)?;
    let proposals: Vec<Proposal> = stats
        .iter()
        .filter_map(|(id, node)| prune_node(expr, stats, id, node, options))
        .collect();
    // Keep a proposal only if no node that contains its node has a
    // proposal.
    Ok(proposals
        .iter()
        .filter(|proposal| {
            !proposals
                .iter()
                .any(|other| is_inside(&proposal.path, &other.path))
        })
        .cloned()
        .collect())
}

/// Returns the mean loss of the program over the samples of the evaluator,
/// and the number of samples that have a residual. The mean is infinite
/// if no sample has a residual.
fn mean_loss<F: Float>(
    evaluator: &mut BlockEvaluator<'_, F>,
    constants: &[F],
    loss: Loss,
) -> (f64, usize) {
    let mut losses = Mean::default();
    evaluator.each_block(constants, Pass::Forward, |block| {
        // A sample for which the expression has no real value has no
        // residual. The caller compares the count of residuals.
        (0..block.len())
            .filter_map(|row| block.residual(row))
            .for_each(|residual| losses.push(loss.value(residual.to_f64())));
    });
    (
        if losses.count == 0 {
            f64::INFINITY
        } else {
            losses.mean
        },
        losses.count,
    )
}

/// The count and the mean of a sequence of numbers. The mean is equal to
/// the mean that [Moments] gives for the same sequence, so a comparison
/// with [BatchTrace::mean_loss] is exact. This accumulator does not
/// compute the other statistics of [Moments], so it is faster.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
struct Mean {
    count: usize,
    mean: f64,
}

impl Mean {
    /// Adds the number to the sequence.
    fn push(&mut self, x: f64) {
        self.count += 1;
        // The update of the mean in `Moments::merge` for one new number.
        self.mean += (x - self.mean) / self.count as f64;
    }
}

/// Returns the loss of each sample, or `None` for a sample with no
/// residual.
fn sample_losses<F: Float>(
    evaluator: &mut BlockEvaluator<'_, F>,
    constants: &[F],
    loss: Loss,
    sample_count: usize,
) -> Vec<Option<f64>> {
    let mut losses = vec![None; sample_count];
    evaluator.each_block(constants, Pass::Forward, |block| {
        losses[block.first_sample()..][..block.len()]
            .iter_mut()
            .enumerate()
            .for_each(|(row, out)| *out = block.residual(row).map(|r| loss.value(r.to_f64())));
    });
    losses
}

/// Returns the shift of one constant with the smallest mean loss, and the
/// decrease of the mean loss. Returns `None` if no shift decreases the
/// loss and keeps the number of residuals.
///
/// `constants` holds the value of each constant of the program of the
/// evaluator. `constant` is the position of the constant that changes, and
/// its value with no shift. A shift of the constant changes the result of
/// one comparison. `margins` holds the position and the margin of each
/// sample that evaluates the comparison, sorted by the margin. A shift
/// between two adjacent margins changes the result of the comparison for
/// the samples on one side. `base` is the mean loss and the number of
/// residuals with no shift.
///
/// A shift past the first margin gives the comparison the same result for
/// all samples, and a shift past the last margin gives the other result.
/// A shift changes only the result of the comparison, so each sample
/// has the loss of one of these two evaluations. Running sums of the
/// difference between the two losses give the loss of each shift. One
/// more evaluation measures the loss of the best shift.
fn best_shift<F: Float>(
    evaluator: &mut BlockEvaluator<'_, F>,
    mut constants: Vec<F>,
    constant: (usize, f64),
    loss: Loss,
    margins: &[(usize, f64)],
    base: (f64, usize),
) -> Option<(f64, f64)> {
    let (position, value) = constant;
    let (first, last) = (margins.first()?.1, margins.last()?.1);
    let spread = last - first;
    let (low, high) = (first - spread - 1.0, last + spread + 1.0);
    let sample_count = evaluator.sample_count();
    let mut losses_at = |shift: f64| {
        constants[position] = F::from_f64(value + shift);
        sample_losses(evaluator, &constants, loss, sample_count)
    };
    // With the shift `low`, each margin is above the shift. With the shift
    // `high`, each margin is below the shift.
    let above = losses_at(low);
    let below = losses_at(high);
    let (sum, count) = above
        .iter()
        .flatten()
        .fold((0.0, 0usize), |(sum, count), x| (sum + x, count + 1));
    // The change of the sum and of the count of the losses if the sample
    // moves from above the shift to below the shift.
    let change = |sample: usize| {
        (
            below[sample].unwrap_or(0.0) - above[sample].unwrap_or(0.0),
            isize::from(below[sample].is_some()) - isize::from(above[sample].is_some()),
        )
    };
    let next_margins = margins.iter().skip(1).map(|(_, m)| Some(*m)).chain([None]);
    let (shift, _) = margins
        .iter()
        .zip(next_margins)
        .scan((0.0, 0isize), |total, ((sample, margin), next)| {
            let (d_sum, d_count) = change(*sample);
            *total = (total.0 + d_sum, total.1 + d_count);
            Some((*margin, next, *total))
        })
        // Samples with the same margin stay on the same side of a shift.
        .filter(|(margin, next, _)| next.is_none_or(|next| next > *margin))
        .map(|(margin, next, total)| (next.map_or(high, |next| (margin + next) / 2.0), total))
        .chain([(low, (0.0, 0))])
        .filter_map(|(shift, (d_sum, d_count))| {
            let candidate_count = count.checked_add_signed(d_count)?;
            (candidate_count == base.1 && candidate_count > 0)
                .then(|| (shift, (sum + d_sum) / candidate_count as f64))
        })
        .min_by(|a, b| a.1.total_cmp(&b.1))?;
    // Measure the loss of the best shift. A shift with the same result for
    // each sample as no shift has no gain.
    constants[position] = F::from_f64(value + shift);
    let (candidate_loss, candidate_count) = mean_loss(evaluator, &constants, loss);
    (candidate_count == base.1 && candidate_loss < base.0)
        .then_some((shift, base.0 - candidate_loss))
}

/// Returns the position of the constant in the constants of the program,
/// or `None` if the node is not a rational constant.
fn constant_position(program: &Program, id: NodeId) -> Option<usize> {
    // The error of the search is the position for an insertion, which has
    // no use here.
    program.constant_ids().binary_search(&id).ok()
}

/// Returns the proposal for the best shift of the right operand of a
/// comparison. `column` is the position of the comparison in the
/// comparisons of the trace. `evaluator` is an evaluator of the program of
/// the trace for the batch of the trace. `base` is the mean loss of the
/// expression and the number of residuals.
fn tune_threshold<F: Float>(
    trace: &BatchTrace<'_, F>,
    evaluator: &mut BlockEvaluator<'_, F>,
    loss: Loss,
    column: usize,
    base: (f64, usize),
) -> Option<Proposal> {
    let (expr, program) = (trace.expr(), trace.program());
    let index = program.index();
    let rhs_id = *index.children(*trace.comparisons().get(column)?).get(1)?;
    let rhs = index.node(expr, rhs_id)?;
    let path = index.path(rhs_id)?;
    // The position and the margin of each sample that evaluates the
    // comparison, sorted by the margin.
    let mut margins: Vec<(usize, f64)> = trace
        .rows()
        .enumerate()
        .filter_map(|(sample, row)| row.margins[column].map(|m| (sample, m.to_f64())))
        .collect();
    margins.sort_by(|a, b| a.1.total_cmp(&b.1));
    // `lhs < rhs` is `margin < 0`. The right operand `rhs + shift` gives
    // `margin < shift`. A constant gets a new value. Any other right
    // operand becomes the sum of the operand and a constant. One program
    // evaluates each shift, because a shift changes only a constant. The
    // program of the trace evaluates the shifts of each constant, so the
    // comparisons with a constant share one evaluator.
    let (shift, gain) = match constant_position(program, rhs_id) {
        Some(position) => best_shift(
            evaluator,
            trace.constants().iter().map(|c| F::from_f64(*c)).collect(),
            (position, trace.constants()[position]),
            loss,
            &margins,
            base,
        ),
        None => {
            let mut with_sum = expr.clone();
            *with_sum.get_mut(path.iter())? = rhs.clone() + Node::constant(0);
            let program = Program::new(&with_sum);
            let position =
                constant_position(&program, program.index().id_at(path.iter().chain([1]))?)?;
            best_shift(
                &mut BlockEvaluator::<F>::new(&program, trace.batch()),
                program.constants(&with_sum).ok()?,
                // The new constant is zero.
                (position, 0.0),
                loss,
                &margins,
                base,
            )
        }
    }?;
    let replacement = match rhs.as_const().map(|c| c.value()) {
        Some(TyValue::Rational(value)) => {
            let TyValue::Rational(shift) = TyValue::try_from(shift).ok()? else {
                return None;
            };
            Node::constant(value + shift)
        }
        _ => rhs.clone() + constant(shift)?,
    };
    Some(Proposal {
        path: path.clone(),
        replacement,
        kind: ProposalKind::Threshold { gain },
    })
}

/// Returns a proposal for each comparison where a different threshold
/// decreases the loss. The largest gain is first.
///
/// A comparison has no gradient, so a gradient method cannot change it.
/// This function tries shifts of the right operand between the observed
/// margins of the comparison (the left operand minus the right operand),
/// and finds the shift with the smallest loss. It tries each gap between
/// two margins, but it evaluates the expression over the batch only three
/// times for one comparison: with the comparison true for all samples,
/// with the comparison false for all samples, and with the best shift.
/// The margins and the loss with no shift come from the trace. The gain of a proposal is the measured
/// decrease of the mean loss, not a prediction. The evaluation uses the
/// float type of the trace, not exact arithmetic.
///
/// The proposals are alternatives. Each gain is for that proposal alone.
///
/// # Errors
///
/// Returns [StrategyError::NoTargets] if the batch has no targets.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, BatchTrace, Loss, tune_thresholds};
/// // The target changes at x = 2.5, not at x = 0.
/// let n: Node = "{0 if x < 0; otherwise 10}".parse().unwrap();
/// let batch = Batch::new([("x", vec![-1.0, 1.0, 2.0, 3.0, 4.0])])
///     .unwrap()
///     .with_targets(vec![0.0, 0.0, 0.0, 10.0, 10.0])
///     .unwrap();
/// let trace = BatchTrace::collect(&n, &batch);
/// let proposals = tune_thresholds(&trace, Loss::SquaredError).unwrap();
/// assert_eq!(
///     proposals[0].apply(&n),
///     Some("{0 if x < 2.5; otherwise 10}".parse().unwrap())
/// );
/// ```
pub fn tune_thresholds<F: Float>(
    trace: &BatchTrace<'_, F>,
    loss: Loss,
) -> Result<Vec<Proposal>, StrategyError> {
    if trace.batch().targets().is_none() {
        return Err(StrategyError::NoTargets);
    }
    let program = trace.program();
    let base = (
        trace.mean_loss(loss).unwrap_or(f64::INFINITY),
        trace.residual_count(),
    );
    let mut evaluator = BlockEvaluator::<F>::new(program, trace.batch());
    let mut proposals: Vec<Proposal> = trace
        .comparisons()
        .iter()
        .enumerate()
        .filter(|(_, id)| {
            matches!(
                program.op(**id),
                Op::Binary(BinaryOp::Cmp(CmpOp::LessThan(_) | CmpOp::GreaterThan(_)))
            )
        })
        .filter_map(|(column, _)| tune_threshold(trace, &mut evaluator, loss, column, base))
        .collect();
    let gain = |proposal: &Proposal| proposal.gain().unwrap_or(0.0);
    proposals.sort_by(|a, b| gain(b).total_cmp(&gain(a)));
    Ok(proposals)
}

/// A value of a node where the mean residual changes sign. See
/// [residual_splits].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ResidualSplit {
    /// The identifier of the node.
    pub id: NodeId,
    /// The value of the node at the split.
    pub at: f64,
    /// The mean residual of the samples with a value of the node below
    /// `at`.
    pub below: f64,
    /// The mean residual of the samples with a value of the node at or
    /// above `at`.
    pub above: f64,
    /// The decrease of the mean squared-error loss if each side gets its
    /// own offset at the root, compared with one offset for all samples.
    pub gain: f64,
}

/// Returns the best split of the node, if the residual changes sign.
fn residual_split(id: NodeId, node: &NodeStats) -> Option<ResidualSplit> {
    let bins: Vec<(f64, f64, f64)> = node
        .binned_residual()
        .bins()
        .map(|(key, count, mean)| (key.lower(), count as f64, mean * count as f64))
        .collect();
    let (total_count, total_sum) = bins
        .iter()
        .fold((0.0, 0.0), |(n, sum), (_, count, bin_sum)| {
            (n + count, sum + bin_sum)
        });
    // The running count and sum of the bins below each bin.
    bins.iter()
        .scan((0.0, 0.0), |(n, sum), (lower, count, bin_sum)| {
            let below = (*n, *sum);
            *n += count;
            *sum += bin_sum;
            Some((*lower, below))
        })
        .skip(1)
        .filter_map(|(at, (n_below, sum_below))| {
            let (n_above, sum_above) = (total_count - n_below, total_sum - sum_below);
            let (below, above) = (sum_below / n_below, sum_above / n_above);
            // An offset equal to the mean residual removes the square of
            // the mean from the mean of the squares. Subtract what one
            // offset for all samples removes.
            let gain = (n_below * below * below + n_above * above * above
                - total_sum * total_sum / total_count)
                / total_count;
            (below * above < 0.0).then_some(ResidualSplit {
                id,
                at,
                below,
                above,
                gain: Loss::SquaredError.value(1.0) * gain,
            })
        })
        .max_by(|a, b| a.gain.total_cmp(&b.gain))
}

/// Returns, for each node, the value where the mean residual changes sign
/// with the largest effect. The largest gain is first.
///
/// A node with such a split shows where the expression is wrong in a way
/// that one offset or scale cannot repair: the expression is too small on
/// one side of the value and too large on the other side. It is a place
/// for a piecewise function or a non-linear term. The position of a split
/// has the resolution of the bins of [NodeStats::binned_residual].
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, residual_splits};
/// // The target is -1 for a negative x and 1 for a positive x. The
/// // expression is zero.
/// let n: Node = "0 * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![-4.0, -3.0, -0.5, 0.5, 3.0, 4.0])])
///     .unwrap()
///     .with_targets(vec![-1.0, -1.0, -1.0, 1.0, 1.0, 1.0])
///     .unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let x = stats.index().id_at([1]).unwrap();
/// let split = residual_splits(&stats).into_iter().find(|s| s.id == x).unwrap();
/// assert!(-0.5 < split.at && split.at <= 0.5);
/// assert_eq!((split.below, split.above), (-1.0, 1.0));
/// ```
pub fn residual_splits(stats: &ExprStats) -> Vec<ResidualSplit> {
    let mut splits: Vec<ResidualSplit> = stats
        .iter()
        .filter_map(|(id, node)| residual_split(id, node))
        .collect();
    splits.sort_by(|a, b| b.gain.total_cmp(&a.gain));
    splits
}

/// The limits for [health].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HealthLimits {
    /// A sum or a difference with a smaller cancellation ratio for some
    /// sample gets a warning. The default is 1e-6.
    pub min_cancellation_ratio: f64,
    /// A node with a larger estimate of the relative rounding error for
    /// some sample gets a warning. The default is 1e-9.
    pub max_rounding_error: f64,
}

impl Default for HealthLimits {
    fn default() -> Self {
        Self {
            min_cancellation_ratio: 1e-6,
            max_rounding_error: 1e-9,
        }
    }
}

/// A numerical problem of one node. See [health].
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum WarningKind {
    /// The operands of a sum or a difference cancel. The field is the
    /// smallest cancellation ratio.
    Cancellation(f64),
    /// The result of the node has a large rounding error if floats
    /// evaluate the expression. The field is the largest estimate of the
    /// relative error.
    RoundingError(f64),
    /// The node has an error for some samples. The fields are the kind of
    /// the error and the number of samples.
    Errors(ErrorKind, u64),
}

/// A numerical problem and the node that has it. See [health].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Warning {
    /// The identifier of the node.
    pub id: NodeId,
    /// The problem.
    pub kind: WarningKind,
}

/// Returns the numerical problems of each node: a cancellation, a large
/// rounding error, and each kind of error that starts at the node.
///
/// A warning shows where an equivalent form of the expression or a guard
/// is needed. Use [select_form] to choose between equivalent forms.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ErrorKind, ExprStats, HealthLimits, Loss, WarningKind, health};
/// let n: Node = "1 / (x - 1)".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])]).unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let warnings = health(&stats, &HealthLimits::default());
/// assert_eq!(warnings.len(), 1);
/// assert_eq!(warnings[0].id, stats.index().root());
/// assert_eq!(warnings[0].kind, WarningKind::Errors(ErrorKind::DivByZero, 1));
/// ```
pub fn health(stats: &ExprStats, limits: &HealthLimits) -> Vec<Warning> {
    stats
        .iter()
        .flat_map(|(id, node)| {
            let cancellation = node
                .cancellation()
                .min()
                .filter(|ratio| *ratio < limits.min_cancellation_ratio)
                .map(WarningKind::Cancellation);
            let rounding = node
                .rounding_error()
                .max()
                .filter(|error| *error > limits.max_rounding_error)
                .map(WarningKind::RoundingError);
            cancellation
                .into_iter()
                .chain(rounding)
                .chain(
                    node.errors()
                        .map(|(kind, count)| WarningKind::Errors(kind, count)),
                )
                .map(move |kind| Warning { id, kind })
        })
        .collect()
}

/// The numerical quality of one form of an expression over a batch. A
/// smaller score is better. The order compares the errors first.
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct FormScore {
    /// The number of samples for which the expression has no real value.
    pub errors: u64,
    /// The largest estimate of the relative rounding error of the value
    /// of the expression.
    pub rounding_error: f64,
}

impl FormScore {
    /// Returns the score of the expression of the statistics. Use it to
    /// compare a form that has statistics with other forms, without a
    /// new evaluation of the batch.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, ExprStats, FormScore, Loss, select_form};
    /// let n: Node = "1 / x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0])]).unwrap();
    /// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
    /// let score = FormScore::of(&stats);
    /// assert_eq!(score.errors, 1);
    /// assert_eq!(select_form([n.clone()], &batch), Some((n, score)));
    /// ```
    pub fn of(stats: &ExprStats) -> Self {
        let root = stats.node(stats.index().root());
        Self {
            errors: root.map_or(0, |r| r.samples() - r.values().count()),
            rounding_error: root.and_then(|r| r.rounding_error().max()).unwrap_or(0.0),
        }
    }
}

/// Returns the form with the best numerical quality over the batch, and
/// its score. The candidates are forms of one expression with equal
/// values, for example the results of different rewrite rules. Returns
/// `None` if there are no candidates.
///
/// The best form has a real value for the most samples. Between forms
/// with the same number of errors, the best form has the smallest
/// estimate of the rounding error. The first candidate wins a tie.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, select_form};
/// let forms: Vec<Node> = vec![
///     "x * x - y * y".parse().unwrap(),
///     "(x - y) * (x + y)".parse().unwrap(),
/// ];
/// // The two terms of the first form cancel when x is near y.
/// let batch = Batch::new([("x", vec![1.000001, 2.0]), ("y", vec![1.0, 1.999999])]).unwrap();
/// let (best, _) = select_form(forms.clone(), &batch).unwrap();
/// assert_eq!(best, forms[1]);
/// ```
pub fn select_form(
    candidates: impl IntoIterator<Item = Node>,
    batch: &Batch,
) -> Option<(Node, FormScore)> {
    candidates
        .into_iter()
        .map(|form| {
            let score = FormScore::of(&ExprStats::collect(&form, batch, Loss::SquaredError));
            (form, score)
        })
        // `min_by` returns the first of two equal items.
        .min_by(|a, b| {
            a.1.errors
                .cmp(&b.1.errors)
                .then(a.1.rounding_error.total_cmp(&b.1.rounding_error))
        })
}

/// Returns the constants that are better fitted by a factor than by an
/// offset. Give them to
/// [Parameters::with_log_scale](crate::Parameters::with_log_scale).
///
/// A constant is in the list if
/// [fittable_constants](crate::fittable_constants) returns it, it is
/// positive, it is an operand of a multiplication or a division, and the
/// other operand is always positive with values that cover a factor of 100
/// or more. For such a scale
/// constant, an offset that is right for the large values is too large for
/// the small values.
///
/// # Errors
///
/// Returns [StrategyError::StaleStatistics] if the statistics were not
/// collected from `expr`.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss, log_space_candidates};
/// let n: Node = "3 * x + 1".parse().unwrap();
/// let batch = Batch::new([("x", vec![0.01, 1.0, 100.0])]).unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// assert_eq!(
///     log_space_candidates(&n, &stats),
///     Ok(vec![stats.index().id_at([0, 0]).unwrap()])
/// );
/// ```
pub fn log_space_candidates(expr: &Node, stats: &ExprStats) -> Result<Vec<NodeId>, StrategyError> {
    check(expr, stats)?;
    let (index, program) = (stats.index(), stats.program());
    let wide = |id: NodeId| {
        stats.node(id).is_some_and(|node| {
            let values = node.values();
            values
                .min()
                .zip(values.max())
                .is_some_and(|(min, max)| min > 0.0 && max >= 100.0 * min)
        })
    };
    let fittable = fittable(program);
    Ok(index
        .ids()
        .zip(expr.iter())
        .filter(|(id, n)| {
            fittable.contains(id)
                && n.as_const()
                    .and_then(|c| c.value().to_f64())
                    .is_some_and(|value| value > 0.0)
        })
        .filter(|(id, _)| {
            index.parent(*id).is_some_and(|parent| {
                matches!(
                    program.op(parent),
                    Op::Binary(BinaryOp::Mul | BinaryOp::Div)
                ) && index
                    .children(parent)
                    .iter()
                    .any(|sibling| sibling != id && wide(*sibling))
            })
        })
        .map(|(id, _)| id)
        .collect())
}

/// Returns a weight for each sample of the batch for the next batch. The
/// mean weight is 1. Give the weights to [Batch::resample].
///
/// A sample has a larger weight if its residual is large, or if one of
/// its comparisons has a small margin, so the sample is near a boundary
/// of a piecewise function. The weight is the sum of two terms:
///
/// - the absolute residual divided by the mean absolute residual,
/// - `boundary_weight * exp(-m / mean_m)`, where `m` is the smallest
///   absolute margin of the comparisons that the sample evaluates.
///
/// A term is zero for a sample that does not have the quantity. If each
/// weight is zero, each sample gets the weight 1. The function does not
/// evaluate the expression. The residuals and the margins come from the
/// trace.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, BatchTrace, resample_weights};
/// let n: Node = "2 * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])])
///     .unwrap()
///     .with_targets(vec![2.0, 4.0, 9.0])
///     .unwrap();
/// // Only the last sample has a residual.
/// let trace = BatchTrace::collect(&n, &batch);
/// assert_eq!(resample_weights(&trace, 1.0), vec![0.0, 0.0, 3.0]);
/// ```
pub fn resample_weights<F: Float>(trace: &BatchTrace<'_, F>, boundary_weight: f64) -> Vec<f64> {
    // The absolute residual and the smallest absolute margin of each
    // sample.
    let samples: Vec<(Option<f64>, Option<f64>)> = trace
        .rows()
        .map(|row| {
            let margin = row
                .margins
                .iter()
                .flatten()
                .map(|margin| margin.to_f64().abs())
                .min_by(f64::total_cmp);
            (row.residual.map(|residual| residual.to_f64().abs()), margin)
        })
        .collect();
    let mean = |values: Moments| values.mean().filter(|m| *m > 0.0);
    let mean_residual = mean(samples.iter().filter_map(|(r, _)| *r).collect());
    let mean_margin = mean(samples.iter().filter_map(|(_, m)| *m).collect());
    let raw: Vec<f64> = samples
        .iter()
        .map(|(residual, margin)| {
            let residual_term = residual
                .zip(mean_residual)
                .map_or(0.0, |(r, mean)| r / mean);
            let boundary_term = margin.map_or(0.0, |m| {
                // If each margin is zero, each sample is at a boundary.
                boundary_weight * mean_margin.map_or(1.0, |mean| (-m / mean).exp())
            });
            residual_term + boundary_term
        })
        .collect();
    let total: f64 = raw.iter().sum();
    if total > 0.0 && total.is_finite() {
        let scale = raw.len() as f64 / total;
        raw.iter().map(|w| w * scale).collect()
    } else {
        vec![1.0; raw.len()]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Returns the exact value of the fraction.
    fn fraction(numerator: i64, denominator: i64) -> TyValue {
        Node::from(Binary::div(numerator, denominator))
            .finite_eval(&())
            .unwrap()
    }

    #[test]
    fn simplest_fraction_finds_the_fraction_of_a_rounded_division() {
        let tolerance = |x: f64| 4.0 * f64::EPSILON * x.abs();
        [
            (1, 3),
            (-2, 7),
            (22, 7),
            (5, 1),
            (-1, 1),
            (0, 1),
            (355, 113),
            (1, 1000),
        ]
        .into_iter()
        .for_each(|(h, k)| {
            let x = h as f64 / k as f64;
            assert_eq!(
                simplest_fraction(x, tolerance(x), 1000),
                Some(fraction(h, k)),
                "{h}/{k}"
            );
        });
    }

    #[test]
    fn simplest_fraction_rejects_a_denominator_above_the_limit() {
        let x = 1.0 / 1001.0;
        assert_eq!(simplest_fraction(x, 4.0 * f64::EPSILON * x, 1000), None);
        // The square root of 2 is not near a fraction with a small
        // denominator.
        let x = 2f64.sqrt();
        assert_eq!(simplest_fraction(x, 4.0 * f64::EPSILON * x, 1000), None);
    }

    #[test]
    fn simplest_fraction_rejects_a_float_with_a_large_magnitude() {
        assert_eq!(simplest_fraction(1e300, 1e290, 1000), None);
        assert_eq!(simplest_fraction(f64::INFINITY, 1.0, 1000), None);
    }

    #[test]
    fn mean_is_equal_to_the_mean_of_the_moments() {
        let values = [0.1, 0.7, -3.25, 1e-9, 12.5, 0.3, 0.3, 1e6];
        let mut mean = Mean::default();
        let mut moments = Moments::default();
        values.iter().for_each(|x| {
            mean.push(*x);
            moments.push(*x);
            assert_eq!(Some(mean.mean), moments.mean());
            assert_eq!(mean.count as u64, moments.count());
        });
    }
}

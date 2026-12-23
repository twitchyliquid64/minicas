//! The search for a dependence of a subexpression on a different variable
//! or subexpression. See [dependences].

use crate::batch::Batch;
use crate::block::{Block, BlockEvaluator, Pass};
use crate::program::Program;
use crate::stats::{AffineSums, Loss};
use crate::strategy::{Proposal, ProposalKind, constant};
use minicas_core::EnumTy;
use minicas_core::ast::{BinaryOp, Embed, Node, NodeId, NodeIndex, UnaryOp};
use std::borrow::Cow;

/// An error from [dependences].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DependenceError {
    /// The batch has no targets.
    #[error("the batch has no targets")]
    NoTargets,
    /// The batch has no column of real values with the name.
    #[error("the batch has no column of real values with the name `{name}`")]
    NoColumn {
        /// The name of the column.
        name: String,
    },
    /// The batch has no column of variants with the name.
    #[error("the batch has no column of variants with the name `{name}`")]
    NoCategories {
        /// The name of the column.
        name: String,
    },
    /// The expression has no node with the identifier.
    #[error("the expression has no node with the identifier {}", .0.index())]
    NoNode(NodeId),
}

/// A quantity that a subexpression can depend on. See [dependences].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Regressor {
    /// A column of real values of the batch. The expression does not need
    /// to have a variable with the name.
    Variable(String),
    /// A column of variants of the batch.
    Categories(String),
    /// A subexpression of the expression.
    Subexpression(NodeId),
}

/// The regressors that [dependences] gives a score to.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Regressors {
    /// Each column of the batch.
    #[default]
    Columns,
    /// The given regressors.
    Only(Vec<Regressor>),
}

/// The subexpressions that [dependences] gives a score to.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Targets {
    /// Each subexpression. For [DependenceForm::Add] and
    /// [DependenceForm::Entries], the subexpressions for which the change
    /// has a different effect: a term that is added to an operand of a
    /// sum, a difference or a negation, or to the other operand of a
    /// product or a quotient with a subexpression that has no variable,
    /// has the same effect as a term that is added to the operation. Only
    /// the operation gets a score.
    #[default]
    Distinct,
    /// The given subexpressions, with each form.
    Only(Vec<NodeId>),
}

/// The change that a [Dependence] makes to a subexpression `v`, for the
/// regressor `u`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DependenceForm {
    /// `v` becomes `v + (a + b * u)`. A constant `c` becomes
    /// `(c + a) + b * u`.
    Add,
    /// `v` becomes `a + b * u`.
    Replace,
    /// `v` becomes `v + e`, where `e` is an embedding with one constant
    /// for each variant of the regressor. A constant becomes the
    /// embedding.
    Entries,
}

/// The options of [dependences].
///
/// ```
/// # use minicas_stats::{DependenceOptions, Regressor, Regressors};
/// let options = DependenceOptions {
///     regressors: Regressors::Only(vec![Regressor::Variable("y".to_string())]),
///     ..DependenceOptions::default()
/// };
/// assert_eq!(options.max_samples, 1024);
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct DependenceOptions {
    /// The subexpressions to change. The default is [Targets::Distinct].
    pub targets: Targets,
    /// The regressors to try. The default is [Regressors::Columns].
    pub regressors: Regressors,
    /// The largest number of samples to evaluate. If the batch has more
    /// samples, the function uses samples at equal distances. The default
    /// is 1024.
    pub max_samples: usize,
    /// A result has a larger [Dependence::advantage]. The default is 0.
    /// An advantage below 1e-9 of the mean loss is rounding error, and is
    /// never a result.
    pub min_advantage: f64,
}

impl Default for DependenceOptions {
    fn default() -> Self {
        Self {
            targets: Targets::default(),
            regressors: Regressors::default(),
            max_samples: 1024,
            min_advantage: 0.0,
        }
    }
}

/// A dependence of a subexpression on a regressor, with its first-order
/// score. See [dependences].
#[derive(Debug, Clone, PartialEq)]
pub struct Dependence {
    /// The identifier of the subexpression to change.
    pub id: NodeId,
    /// The regressor.
    pub regressor: Regressor,
    /// The change to the subexpression.
    pub form: DependenceForm,
    /// The predicted decrease of the mean squared-error loss. The
    /// prediction is to first order.
    pub predicted_gain: f64,
    /// The predicted decrease of the mean squared-error loss from the same
    /// number of new constants with no regressor. For
    /// [DependenceForm::Add] and [DependenceForm::Entries], the baseline
    /// is the best offset of the subexpression. For
    /// [DependenceForm::Replace], the baseline is the best offset and
    /// scale of the subexpression.
    pub baseline_gain: f64,
    /// The number of samples that gave the score.
    pub samples: usize,
    /// The change to the expression. Its constants are the least squares
    /// solution of the first-order model.
    pub proposal: Proposal,
}

impl Dependence {
    /// Returns the predicted gain minus the baseline gain: the part of the
    /// gain that needs the regressor.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, DependenceOptions, dependences};
    /// let n: Node = "2 * x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0, 4.0]), ("y", vec![2.0, -1.0, 0.5, 3.0])])
    ///     .unwrap()
    ///     .with_targets(vec![4.0, 3.0, 6.5, 11.0])
    ///     .unwrap();
    /// let found = dependences(&n, &batch, &DependenceOptions::default()).unwrap();
    /// assert!(found[0].advantage() > 0.0);
    /// assert_eq!(found[0].advantage(), found[0].predicted_gain - found[0].baseline_gain);
    /// ```
    pub fn advantage(&self) -> f64 {
        self.predicted_gain - self.baseline_gain
    }
}

/// A subexpression that gets a score.
struct Target<'a> {
    id: NodeId,
    node: &'a Node,
    /// True if the subexpression gets a score for [DependenceForm::Add]
    /// and [DependenceForm::Entries].
    additive: bool,
}

/// The values of a regressor with real values.
#[derive(Clone, Copy)]
enum Value<'a> {
    /// A column of the batch.
    Column { name: &'a str, values: &'a [f64] },
    /// A subexpression.
    Node { id: NodeId, node: &'a Node },
}

impl Value<'_> {
    /// Returns the value for the sample at `row` of the block, or `None`
    /// if the regressor has no real value for the sample.
    fn get(&self, block: &Block<'_, f64>, row: usize) -> Option<f64> {
        match self {
            Self::Column { values, .. } => Some(values[block.first_sample() + row]),
            Self::Node { id, .. } => block.real(*id, row),
        }
    }

    /// Returns the expression of the regressor.
    fn expr(&self) -> Node {
        match self {
            Self::Column { name, .. } => Node::var(*name),
            Self::Node { node, .. } => (*node).clone(),
        }
    }
}

/// The values of a regressor.
#[derive(Clone, Copy)]
enum Source<'a> {
    Value(Value<'a>),
    /// A column of variants: its name, its type and the position of the
    /// variant of each sample.
    Categories {
        name: &'a str,
        ty: &'a EnumTy,
        positions: &'a [u32],
    },
}

/// The sums of a target for a regressor with real values. `s` is the
/// sensitivity of the target, `r` is the residual, `v` is the value of
/// the target and `u` is the value of the regressor.
#[derive(Default)]
struct LinearSums {
    /// The fit of `r = s * (a + b * u)`.
    add: AffineSums,
    /// The fit of `r + s * v = s * (a + b * u)`.
    replace: AffineSums,
    /// The fit of `r = s * (a + b * v)`.
    own: AffineSums,
    /// The sum of `(r + s * v)^2 - r^2`.
    shift: f64,
    samples: usize,
}

impl LinearSums {
    fn push(&mut self, s: f64, r: f64, v: f64, u: f64) {
        self.add.push(s, r, u);
        self.replace.push(s, r + s * v, u);
        self.own.push(s, r, v);
        self.shift += s * v * (2.0 * r + s * v);
        self.samples += 1;
    }
}

/// The sums of a target for a column of variants.
struct GroupSums {
    /// For each variant, the sum of `s * s` and the sum of `s * r`.
    groups: Vec<(f64, f64)>,
    samples: usize,
}

impl GroupSums {
    fn push(&mut self, s: f64, r: f64, position: usize) {
        let group = &mut self.groups[position];
        group.0 += s * s;
        group.1 += s * r;
        self.samples += 1;
    }
}

/// The sums of one target for one regressor.
enum Score<'a> {
    Linear {
        regressor: &'a Regressor,
        value: Value<'a>,
        sums: LinearSums,
    },
    Groups {
        regressor: &'a Regressor,
        name: &'a str,
        ty: &'a EnumTy,
        positions: &'a [u32],
        sums: GroupSums,
    },
}

impl<'a> Score<'a> {
    fn new(regressor: &'a Regressor, source: Source<'a>) -> Self {
        match source {
            Source::Value(value) => Self::Linear {
                regressor,
                value,
                sums: LinearSums::default(),
            },
            Source::Categories {
                name,
                ty,
                positions,
            } => Self::Groups {
                regressor,
                name,
                ty,
                positions,
                sums: GroupSums {
                    groups: vec![(0.0, 0.0); ty.len()],
                    samples: 0,
                },
            },
        }
    }
}

/// A result of a [Score] before the conversion to the mean loss: the form,
/// the decrease of the sum of the squares of the residuals, the same for
/// the baseline, and the new subexpression.
type Found = (DependenceForm, f64, f64, Node);

/// Returns `offset + scale * regressor`, or `None` if a coefficient has
/// no exact value.
fn linear(offset: f64, scale: f64, regressor: Node) -> Option<Node> {
    Some(constant(offset)? + constant(scale)? * regressor)
}

/// Returns the value of the node if the node is a rational constant.
fn constant_value(node: &Node) -> Option<f64> {
    node.as_const().and_then(|c| c.value().to_f64())
}

impl Score<'_> {
    /// Returns the regressor and the number of samples of the score.
    fn summary(&self) -> (&Regressor, usize) {
        match self {
            Self::Linear {
                regressor, sums, ..
            } => (regressor, sums.samples),
            Self::Groups {
                regressor, sums, ..
            } => (regressor, sums.samples),
        }
    }

    /// Returns the result for each form that applies to the target.
    fn found(&self, target: &Target<'_>) -> Vec<Found> {
        match self {
            Self::Linear { value, sums, .. } => {
                let add = target
                    .additive
                    .then(|| {
                        let fit = sums.add.fit().filter(|fit| fit.scale != 0.0)?;
                        let term = match constant_value(target.node) {
                            Some(c) => linear(c + fit.offset, fit.scale, value.expr())?,
                            None => {
                                target.node.clone() + linear(fit.offset, fit.scale, value.expr())?
                            }
                        };
                        Some((DependenceForm::Add, fit.gain, sums.add.offset_gain()?, term))
                    })
                    .flatten();
                // A subexpression with no variable has one value, so
                // `Replace` is the same change as `Add`.
                let replace = target.node.variables().next().and_then(|_| {
                    let fit = sums.replace.fit().filter(|fit| fit.scale != 0.0)?;
                    Some((
                        DependenceForm::Replace,
                        fit.gain - sums.shift,
                        sums.own.fit()?.gain,
                        linear(fit.offset, fit.scale, value.expr())?,
                    ))
                });
                add.into_iter().chain(replace).collect()
            }
            Self::Groups { name, ty, sums, .. } => target
                .additive
                .then(|| {
                    let (ss, sr) = sums
                        .groups
                        .iter()
                        .fold((0.0, 0.0), |(ss, sr), group| (ss + group.0, sr + group.1));
                    let baseline = (ss > 0.0).then(|| sr * sr / ss)?;
                    // A variant with no sensitivity keeps the value of the
                    // subexpression.
                    let offsets = sums
                        .groups
                        .iter()
                        .map(|(ss, sr)| if *ss > 0.0 { sr / ss } else { 0.0 });
                    let gain = sums
                        .groups
                        .iter()
                        .zip(offsets.clone())
                        .map(|((_, sr), offset)| offset * sr)
                        .sum();
                    let base = constant_value(target.node);
                    let entries: Vec<Node> = offsets
                        .map(|offset| constant(base.unwrap_or(0.0) + offset))
                        .collect::<Option<_>>()?;
                    let embedding = Node::from(
                        Embed::new(*name, (*ty).clone(), entries)
                            .expect("there is one rational entry for each variant of the type"),
                    );
                    let term = match base {
                        Some(_) => embedding,
                        None => target.node.clone() + embedding,
                    };
                    Some((DependenceForm::Entries, gain, baseline, term))
                })
                .flatten()
                .into_iter()
                .collect(),
        }
    }
}

/// Returns the batch, or the batch with `max` samples at equal distances
/// if the batch has more samples.
fn subsample(batch: &Batch, max: usize) -> Cow<'_, Batch> {
    let count = batch.sample_count();
    if count <= max {
        return Cow::Borrowed(batch);
    }
    let rows: Vec<usize> = (0..max).map(|i| i * count / max).collect();
    Cow::Owned(batch.select(&rows))
}

/// Returns the values of the regressor.
fn source<'a>(
    expr: &'a Node,
    index: &NodeIndex,
    batch: &'a Batch,
    regressor: &'a Regressor,
) -> Result<Source<'a>, DependenceError> {
    match regressor {
        Regressor::Variable(name) => batch
            .column(name)
            .map(|values| Source::Value(Value::Column { name, values }))
            .ok_or_else(|| DependenceError::NoColumn { name: name.clone() }),
        Regressor::Categories(name) => batch
            .category_positions(name)
            .map(|(ty, positions)| Source::Categories {
                name,
                ty,
                positions,
            })
            .ok_or_else(|| DependenceError::NoCategories { name: name.clone() }),
        Regressor::Subexpression(id) => index
            .node(expr, *id)
            .map(|node| Source::Value(Value::Node { id: *id, node }))
            .ok_or(DependenceError::NoNode(*id)),
    }
}

/// Returns true if a term that is added to the node has the same effect
/// as a term that is added to the parent of the node.
fn same_as_parent(expr: &Node, index: &NodeIndex, id: NodeId) -> bool {
    let Some(parent) = index.parent(id) else {
        return false;
    };
    let node = |id: NodeId| index.node(expr, id);
    let has_no_variable =
        |id: &NodeId| node(*id).is_some_and(|operand| operand.variables().next().is_none());
    // The other operand of the parent, and true if the node is the left
    // operand.
    let other = match index.children(parent) {
        [a, b] if *a == id => Some((b, true)),
        [a, b] if *b == id => Some((a, false)),
        _ => None,
    };
    match node(parent) {
        Some(Node::Unary(unary)) => unary.op == UnaryOp::Negate,
        Some(Node::Binary(binary)) => match (binary.op, other) {
            (BinaryOp::Add | BinaryOp::Sub, _) => true,
            (BinaryOp::Mul, Some((other, _))) => has_no_variable(other),
            (BinaryOp::Div, Some((other, true))) => has_no_variable(other),
            _ => false,
        },
        _ => false,
    }
}

/// Returns true if the regressor is the target, so a dependence of the
/// target on the regressor is not a new dependence.
fn is_target(target: &Target<'_>, source: &Source<'_>) -> bool {
    match source {
        Source::Value(Value::Column { name, .. }) => {
            target.node.as_var().is_some_and(|v| v.ident() == *name)
        }
        Source::Value(Value::Node { node, .. }) => *node == target.node,
        Source::Categories { name, .. } => matches!(
            target.node,
            Node::Embed(embed) if embed.selector().ident() == *name
        ),
    }
}

/// Finds the subexpressions that fit the targets better if they depend on
/// a different variable or subexpression. The largest predicted gain is
/// first. Each result has a [Dependence::advantage] above zero.
///
/// For a subexpression with the value `v`, a change of `d` to the value
/// changes the root by `s * d` to first order, where `s` is the derivative
/// of the root with respect to the subexpression. The function finds, by
/// least squares, the change that depends on a regressor `u` and that
/// makes `s * d` nearest to the residual. [DependenceForm] lists the
/// changes. One evaluation of the batch gives the sums for each pair of a
/// subexpression and a regressor.
///
/// # Limits
///
/// - The gain is a prediction to first order. It is exact only if the
///   root is a linear function of the subexpression. Apply the proposal,
///   fit the constants and measure the loss before you keep the change.
/// - The dependence is linear in the regressor. A regressor with an
///   effect that is not linear, such as a square or a threshold, can get
///   no score. Give the square as a regressor to find it.
/// - A subexpression that changes the root only through a condition gets
///   no score. A subexpression inside a subexpression with no variable
///   gets no score; the outer subexpression gets one.
/// - The score of a pair uses the samples for which the residual, the
///   subexpression and the regressor have real values.
///
/// # Choice of the pairs
///
/// The cost is in proportion to the number of targets times the number of
/// regressors times the number of samples. [DependenceOptions] limits each
/// of them. [Dependence::baseline_gain] is the gain of the same number of
/// new constants with no regressor, so [Dependence::advantage] is the
/// part of the gain that the regressor gives. A pair with no advantage
/// is not a result: an offset or a scale gives the same gain. A regressor
/// that is the target gets no score.
///
/// # Errors
///
/// Returns [DependenceError::NoTargets] if the batch has no targets,
/// [DependenceError::NoColumn] or [DependenceError::NoCategories] if the
/// batch does not have the column of a regressor, and
/// [DependenceError::NoNode] if the expression does not have a given
/// node.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{
/// #     Batch, DependenceForm, DependenceOptions, Regressor, dependences,
/// # };
/// // The target is y + z.
/// let n: Node = "x + z".parse().unwrap();
/// let batch = Batch::new([
///     ("x", vec![1.0, -2.0, 0.5, 3.0, -1.0, 2.0]),
///     ("y", vec![2.0, 1.0, -1.0, 0.0, 3.0, -2.0]),
///     ("z", vec![0.0, 1.0, 4.0, -1.0, 2.0, 2.5]),
/// ])
/// .unwrap()
/// .with_targets(vec![2.0, 2.0, 3.0, -1.0, 5.0, 0.5])
/// .unwrap();
/// let found = dependences(&n, &batch, &DependenceOptions::default()).unwrap();
/// let best = &found[0];
/// let x = Node::var("x");
/// assert_eq!(best.proposal.path.iter().count(), 1);
/// assert_eq!(n.get(best.proposal.path.iter()), Some(&x));
/// assert_eq!(best.regressor, Regressor::Variable("y".to_string()));
/// assert_eq!(best.form, DependenceForm::Replace);
/// ```
pub fn dependences(
    expr: &Node,
    batch: &Batch,
    options: &DependenceOptions,
) -> Result<Vec<Dependence>, DependenceError> {
    if batch.targets().is_none() {
        return Err(DependenceError::NoTargets);
    }
    let program = Program::new(expr);
    let index = program.index();
    let sample = subsample(batch, options.max_samples);
    let columns: Vec<Regressor>;
    let regressors: &[Regressor] = match &options.regressors {
        Regressors::Only(regressors) => regressors,
        Regressors::Columns => {
            columns = sample
                .names()
                .map(|name| match sample.column(name) {
                    Some(_) => Regressor::Variable(name.to_string()),
                    None => Regressor::Categories(name.to_string()),
                })
                .collect();
            &columns
        }
    };
    let sources: Vec<(&Regressor, Source<'_>)> = regressors
        .iter()
        .map(|regressor| Ok((regressor, source(expr, index, &sample, regressor)?)))
        .collect::<Result<_, DependenceError>>()?;
    let target = |id: NodeId, additive: bool| {
        index
            .node(expr, id)
            .map(|node| Target { id, node, additive })
            .ok_or(DependenceError::NoNode(id))
    };
    let targets: Vec<Target<'_>> = match &options.targets {
        Targets::Only(ids) => ids
            .iter()
            .map(|id| target(*id, true))
            .collect::<Result<_, _>>(),
        Targets::Distinct => index
            .ids()
            .map(|id| target(id, !same_as_parent(expr, index, id)))
            .collect(),
    }?;
    let mut scores: Vec<(Target<'_>, Vec<Score<'_>>)> = targets
        .into_iter()
        .map(|target| {
            let scores = sources
                .iter()
                .filter(|(_, source)| !is_target(&target, source))
                .map(|(regressor, source)| Score::new(regressor, *source))
                .collect();
            (target, scores)
        })
        .collect();
    let constants: Vec<f64> = program
        .constants(expr)
        .expect("the program is the program of the expression");
    let ids: Vec<NodeId> = scores.iter().map(|(target, _)| target.id).collect();
    // The number of samples with a residual, and the sum of the squares
    // of the residuals.
    let (mut count, mut squares) = (0usize, 0.0);
    // The side effects on the sums dominate, so the visit of a block uses
    // loops.
    BlockEvaluator::<f64>::with_sensitivities(&program, &sample, &ids).each_block(
        &constants,
        Pass::Backward,
        |block| {
            let residuals: Vec<Option<f64>> =
                (0..block.len()).map(|row| block.residual(row)).collect();
            count += residuals.iter().flatten().count();
            squares += residuals.iter().flatten().map(|r| r * r).sum::<f64>();
            for (target, scores) in &mut scores {
                let Some(sensitivities) = block.sensitivities(target.id) else {
                    continue;
                };
                // The residual, the sensitivity and the value of the
                // target for each sample that has them.
                let rows: Vec<(usize, f64, f64, f64)> = residuals
                    .iter()
                    .zip(sensitivities)
                    .enumerate()
                    .filter_map(|(row, (r, s))| Some((row, (*r)?, *s, block.real(target.id, row)?)))
                    .collect();
                for score in scores {
                    match score {
                        Score::Linear { value, sums, .. } => {
                            for (row, r, s, v) in &rows {
                                if let Some(u) = value.get(block, *row) {
                                    sums.push(*s, *r, *v, u);
                                }
                            }
                        }
                        Score::Groups {
                            positions, sums, ..
                        } => {
                            for (row, r, s, _) in &rows {
                                // The cast is exact: a position fits in a
                                // `usize`.
                                let position = positions[block.first_sample() + row] as usize;
                                sums.push(*s, *r, position);
                            }
                        }
                    }
                }
            }
        },
    );
    if count == 0 {
        return Ok(Vec::new());
    }
    // The loss is half of the square of the residual.
    let to_mean = Loss::SquaredError.value(1.0) / count as f64;
    // A smaller advantage is rounding error.
    let floor = (1e-9 * to_mean * squares).max(options.min_advantage);
    let mut found: Vec<Dependence> = scores
        .iter()
        .flat_map(|(target, scores)| {
            scores.iter().flat_map(move |score| {
                let (regressor, samples) = score.summary();
                score.found(target).into_iter().filter_map(
                    move |(form, gain, baseline, replacement)| {
                        let predicted_gain = to_mean * gain;
                        Some(Dependence {
                            id: target.id,
                            regressor: regressor.clone(),
                            form,
                            predicted_gain,
                            baseline_gain: to_mean * baseline,
                            samples,
                            proposal: Proposal {
                                path: index.path(target.id)?.clone(),
                                replacement,
                                kind: ProposalKind::Dependence { predicted_gain },
                            },
                        })
                    },
                )
            })
        })
        .filter(|dependence| dependence.advantage() > floor)
        .collect();
    found.sort_by(|a, b| b.predicted_gain.total_cmp(&a.predicted_gain));
    Ok(found)
}

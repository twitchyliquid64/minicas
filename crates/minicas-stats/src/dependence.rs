//! The search for a dependence of a subexpression on a different variable
//! or subexpression. See [dependences].

use crate::batch::Batch;
use crate::block::{Block, BlockEvaluator, Pass};
use crate::fit::solve;
use crate::program::Program;
use crate::stats::{AffineSums, Loss};
use crate::strategy::{Proposal, ProposalKind, constant};
use minicas_core::EnumTy;
use minicas_core::ast::{BinaryOp, Embed, Node, NodeId, NodeIndex, UnaryOp};
use std::borrow::Cow;
use std::cell::OnceCell;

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
    /// The two columns of a [Regressor::CategoryPair] have different
    /// enumeration types.
    #[error("the columns `{first}` and `{second}` have different enumeration types")]
    DifferentTypes {
        /// The name of the first column.
        first: String,
        /// The name of the second column.
        second: String,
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
    /// Two columns of variants of the batch that have the same enumeration
    /// type, for [DependenceForm::SharedEntries]. [Regressors::Columns]
    /// does not include a pair.
    CategoryPair(String, String),
    /// A subexpression of the expression.
    Subexpression(NodeId),
}

/// The regressors that [dependences] gives a score to.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Regressors {
    /// Each column of the batch. A [Regressor::CategoryPair] is not
    /// included.
    #[default]
    Columns,
    /// The given regressors.
    Only(Vec<Regressor>),
}

/// The subexpressions that [dependences] gives a score to.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Targets {
    /// Each subexpression. For [DependenceForm::Add],
    /// [DependenceForm::Entries] and [DependenceForm::SharedEntries], the
    /// subexpressions for which the change
    /// has a different effect: a term that is added to an operand of a
    /// sum, a difference or a negation, or to the other operand of a
    /// product or a quotient with a subexpression that has no variable,
    /// has the same effect as a term that is added to the operation. Only
    /// the operation gets a score.
    ///
    /// For [DependenceForm::Scale], a factor for an operand of a product,
    /// a quotient or a negation has the same effect as a factor for the
    /// operation. Only the highest of these operations gets a score. It
    /// gets no score if one of its factors has no variable:
    /// [DependenceForm::Entries] for that factor is the same change.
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
    /// `v` becomes `v * e`, where `e` is an embedding with one constant
    /// for each variant of the regressor. `v` has a variable: for a
    /// subexpression with no variable, [DependenceForm::Entries] is the
    /// same change.
    Scale,
    /// `v` becomes `v + (e1 + e2)` for a [Regressor::CategoryPair]. `e1`
    /// is an embedding for the first column and `e2` is an embedding for
    /// the second column. The two embeddings have the same entries. A
    /// constant becomes `e1 + e2`.
    ///
    /// The expression has no relation between the two embeddings. A fit
    /// of the constants changes their entries independently.
    SharedEntries,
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
    /// [DependenceForm::Add], [DependenceForm::Entries] and
    /// [DependenceForm::SharedEntries], the baseline is the best offset of
    /// the subexpression. For
    /// [DependenceForm::Replace], the baseline is the best offset and
    /// scale of the subexpression. For [DependenceForm::Scale], the
    /// baseline is the best scale of the subexpression.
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
    /// True if the subexpression gets a score for [DependenceForm::Add],
    /// [DependenceForm::Entries] and [DependenceForm::SharedEntries].
    additive: bool,
    /// True if the subexpression gets a score for [DependenceForm::Scale]
    /// when no factor of the subexpression is an embedding of the
    /// regressor.
    scale: bool,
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
    /// Two columns of variants with the same type: their names, their
    /// type and the positions of the two variants of each sample.
    CategoryPair {
        names: (&'a str, &'a str),
        ty: &'a EnumTy,
        positions: (&'a [u32], &'a [u32]),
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

/// The forms that a target gets a score for with a column of variants.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GroupForms {
    /// [DependenceForm::Entries].
    Offset,
    /// [DependenceForm::Scale].
    Scale,
    /// [DependenceForm::Entries] and [DependenceForm::Scale].
    Both,
}

impl GroupForms {
    /// Returns the forms, or `None` if the target gets no score.
    fn new(offset: bool, scale: bool) -> Option<Self> {
        match (offset, scale) {
            (true, true) => Some(Self::Both),
            (true, false) => Some(Self::Offset),
            (false, true) => Some(Self::Scale),
            (false, false) => None,
        }
    }

    fn has_offset(self) -> bool {
        self != Self::Scale
    }

    fn has_scale(self) -> bool {
        self != Self::Offset
    }
}

/// The sums of a target for a column of variants.
struct GroupSums {
    forms: GroupForms,
    /// For each variant, the sums of `s * s`, `s * r`, `t * t` and
    /// `t * r`, where `t` is `s * v`. The sums of a form that is not in
    /// `forms` are zero. The four sums of a variant are adjacent, so one
    /// sample changes one cache line.
    groups: Vec<[f64; 4]>,
    samples: usize,
}

impl GroupSums {
    /// Adds the samples of a block. `rows` has the row, the residual, the
    /// sensitivity and the value of the target for each sample.
    /// `positions` has the position of the variant for each row of the
    /// block.
    fn push_block(&mut self, rows: &[(usize, f64, f64, f64)], positions: &[u32]) {
        // The cast of a position is exact: a position fits in a `usize`.
        // The side effects on the sums dominate, so each form has a loop.
        // The choice of the form is outside the loop of the samples.
        let groups = &mut self.groups;
        match self.forms {
            GroupForms::Offset => {
                for (row, r, s, _) in rows {
                    let group = &mut groups[positions[*row] as usize];
                    group[0] += s * s;
                    group[1] += s * r;
                }
            }
            GroupForms::Scale => {
                for (row, r, s, v) in rows {
                    let t = s * v;
                    let group = &mut groups[positions[*row] as usize];
                    group[2] += t * t;
                    group[3] += t * r;
                }
            }
            GroupForms::Both => {
                for (row, r, s, v) in rows {
                    let t = s * v;
                    let group = &mut groups[positions[*row] as usize];
                    group[0] += s * s;
                    group[1] += s * r;
                    group[2] += t * t;
                    group[3] += t * r;
                }
            }
        }
        self.samples += rows.len();
    }
}

/// Returns the sum of `w * w` and the sum of `w * r` of each variant for
/// the form: `w` is `s` for [GroupForms::Offset] and `s * v` for
/// [GroupForms::Scale].
fn weights(groups: &[[f64; 4]], scale: bool) -> impl Iterator<Item = (f64, f64)> + '_ {
    let first = if scale { 2 } else { 0 };
    groups
        .iter()
        .map(move |group| (group[first], group[first + 1]))
}

/// Solves `r = w * coefficient` by least squares, with one coefficient
/// for each variant. An item is the sum of `w * w` and the sum of `w * r`
/// of a variant. Returns the decrease of the sum of the squares of the
/// residuals, and the decrease from one coefficient for all variants.
/// Returns `None` if no variant has a weight.
fn group_gains(sums: impl Iterator<Item = (f64, f64)>) -> Option<(f64, f64)> {
    let (gain, ww, wr) = sums.fold((0.0, 0.0, 0.0), |(gain, all_ww, all_wr), (ww, wr)| {
        let gain = if ww > 0.0 { gain + wr * wr / ww } else { gain };
        (gain, all_ww + ww, all_wr + wr)
    });
    (ww > 0.0).then(|| (gain, wr * wr / ww))
}

/// Returns the embedding with the entry `base + coefficient` for each
/// variant, where the coefficient is the least squares solution of
/// `r = w * coefficient`. The coefficient is zero for a variant with no
/// weight. Returns `None` if an entry has no exact value.
fn embedding(
    name: &str,
    ty: &EnumTy,
    base: f64,
    sums: impl Iterator<Item = (f64, f64)>,
) -> Option<Node> {
    let entries: Vec<Node> = sums
        .map(|(ww, wr)| constant(base + if ww > 0.0 { wr / ww } else { 0.0 }))
        .collect::<Option<_>>()?;
    Some(Node::from(Embed::new(name, ty.clone(), entries).expect(
        "there is one rational entry for each variant of the type",
    )))
}

/// The sums of a target for two columns of variants with one type. The
/// change of the value for a sample is `t[g] + t[h]`, where `g` and `h`
/// are the positions of its two variants and `t` has one unknown for each
/// variant of the type.
struct PairSums {
    /// The number of variants of the type.
    variants: usize,
    /// The sum of `s * s` for each pair of positions. The item for
    /// `(g, h)` is at `g * variants + h`.
    cross: Vec<f64>,
    /// For each variant, the sum of `s * r` over the samples with the
    /// variant in the first column, plus the same for the second column.
    rhs: Vec<f64>,
    samples: usize,
    /// The solution. The search for the results and the new subexpression
    /// use it, and it is the larger cost, so the first use keeps it.
    fit: OnceCell<Option<PairFit>>,
}

/// The least squares solution of a [PairSums].
struct PairFit {
    /// The decrease of the sum of the squares of the residuals.
    gain: f64,
    /// The decrease from the best offset.
    baseline: f64,
    /// The value of `t` for each variant. It is zero for a variant that
    /// no sample has.
    entries: Vec<f64>,
}

impl PairSums {
    fn new(variants: usize) -> Self {
        Self {
            variants,
            cross: vec![0.0; variants * variants],
            rhs: vec![0.0; variants],
            samples: 0,
            fit: OnceCell::new(),
        }
    }

    /// Adds the samples of a block. `rows` has the row, the residual, the
    /// sensitivity and the value of the target for each sample. `first`
    /// and `second` have the positions of the two variants for each row
    /// of the block.
    fn push_block(&mut self, rows: &[(usize, f64, f64, f64)], first: &[u32], second: &[u32]) {
        // The cast of a position is exact: a position fits in a `usize`.
        // The side effects on the sums dominate, so this is a loop.
        for (row, r, s, _) in rows {
            let (g, h) = (first[*row] as usize, second[*row] as usize);
            self.cross[g * self.variants + h] += s * s;
            self.rhs[g] += s * r;
            self.rhs[h] += s * r;
        }
        self.samples += rows.len();
    }

    /// Returns the solution, or `None` if no sample has a sensitivity or
    /// the solution is not finite.
    fn fit(&self) -> Option<&PairFit> {
        self.fit.get_or_init(|| self.solve()).as_ref()
    }

    /// Solves the normal equations `A * t = rhs` of the least squares
    /// problem `r = s * (t[g] + t[h])`.
    fn solve(&self) -> Option<PairFit> {
        let n = self.variants;
        let cross = |g: usize, h: usize| self.cross[g * n + h];
        // A sample with the positions `(g, h)` adds `s * s` to the items
        // `(g, g)`, `(h, h)`, `(g, h)` and `(h, g)` of `A`. So the
        // diagonal item of a variant is the sum of its row and of its
        // column of `cross`, plus two times the diagonal item of `cross`.
        let diagonal: Vec<f64> = (0..n)
            .map(|g| {
                let row: f64 = self.cross[g * n..(g + 1) * n].iter().sum();
                let column: f64 = self.cross.iter().skip(g).step_by(n).sum();
                row + column + 2.0 * cross(g, g)
            })
            .collect();
        let ss: f64 = self.cross.iter().sum();
        // Each sample is in two items of `rhs`.
        let sr = 0.5 * self.rhs.iter().sum::<f64>();
        let baseline = (ss > 0.0).then(|| sr * sr / ss)?;
        // A variant that no sample has keeps the entry zero, and is not
        // an unknown.
        let active: Vec<usize> = (0..n).filter(|g| diagonal[*g] > 0.0).collect();
        // `A` is singular if no cycle of the pairs has an odd length, for
        // example if no variant is in the two columns. A small increase
        // of the diagonal selects a solution with small entries. Its
        // effect on a system that is not singular is below the precision
        // of the first-order model.
        let system: Vec<Vec<f64>> = active
            .iter()
            .map(|g| {
                active
                    .iter()
                    .map(|h| {
                        if g == h {
                            diagonal[*g] * (1.0 + 1e-9)
                        } else {
                            cross(*g, *h) + cross(*h, *g)
                        }
                    })
                    .chain([self.rhs[*g]])
                    .collect()
            })
            .collect();
        let solution = solve(system)?;
        let gain: f64 = active
            .iter()
            .zip(&solution)
            .map(|(g, t)| self.rhs[*g] * t)
            .sum();
        let entries = active
            .iter()
            .zip(&solution)
            .fold(vec![0.0; n], |mut entries, (g, t)| {
                entries[*g] = *t;
                entries
            });
        gain.is_finite().then_some(PairFit {
            gain,
            baseline,
            entries,
        })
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
    Pair {
        regressor: &'a Regressor,
        names: (&'a str, &'a str),
        ty: &'a EnumTy,
        positions: (&'a [u32], &'a [u32]),
        sums: PairSums,
    },
}

impl<'a> Score<'a> {
    /// Returns the empty sums of the target for the regressor, or `None`
    /// if no form applies to the pair.
    fn new(target: &Target<'_>, regressor: &'a Regressor, source: Source<'a>) -> Option<Self> {
        match source {
            Source::Value(value) => Some(Self::Linear {
                regressor,
                value,
                sums: LinearSums::default(),
            }),
            Source::Categories {
                name,
                ty,
                positions,
            } => {
                let is_embedding = |factor: &Node| matches!(factor, Node::Embed(embed) if embed.selector().ident() == name);
                // A factor that is an embedding of the regressor has one
                // constant for each variant, so a second embedding is not
                // a new dependence.
                let scale = target.scale && !any_factor(target.node, &is_embedding);
                GroupForms::new(target.additive, scale).map(|forms| Self::Groups {
                    regressor,
                    name,
                    ty,
                    positions,
                    sums: GroupSums {
                        forms,
                        groups: vec![[0.0; 4]; ty.len()],
                        samples: 0,
                    },
                })
            }
            Source::CategoryPair {
                names,
                ty,
                positions,
            } => target.additive.then(|| Self::Pair {
                regressor,
                names,
                ty,
                positions,
                sums: PairSums::new(ty.len()),
            }),
        }
    }
}

/// Returns true if the predicate is true for a factor of the node. The
/// factors of a product, a quotient or a negation are the factors of its
/// operands. A different node is its one factor.
fn any_factor(node: &Node, predicate: &impl Fn(&Node) -> bool) -> bool {
    match node {
        Node::Binary(binary) if matches!(binary.op, BinaryOp::Mul | BinaryOp::Div) => {
            any_factor(&binary.lhs, predicate) || any_factor(&binary.rhs, predicate)
        }
        Node::Unary(unary) if unary.op == UnaryOp::Negate => any_factor(&unary.val, predicate),
        _ => predicate(node),
    }
}

/// Returns true if the node has a variable.
fn has_variable(node: &Node) -> bool {
    node.variables().next().is_some()
}

/// A result of a [Score] before the conversion to the mean loss: the form,
/// the decrease of the sum of the squares of the residuals, and the same
/// for the baseline.
type Found = (DependenceForm, f64, f64);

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
            Self::Pair {
                regressor, sums, ..
            } => (regressor, sums.samples),
        }
    }

    /// Returns the result for each form that applies to the target. It
    /// does not make the new subexpression: most results have no
    /// advantage, and the exact constants of a subexpression have a cost.
    fn found(&self, target: &Target<'_>) -> impl Iterator<Item = Found> + use<> {
        let (first, second) = match self {
            Self::Linear { sums, .. } => {
                let add = target
                    .additive
                    .then(|| {
                        let fit = sums.add.fit().filter(|fit| fit.scale != 0.0)?;
                        Some((DependenceForm::Add, fit.gain, sums.add.offset_gain()?))
                    })
                    .flatten();
                // A subexpression with no variable has one value, so
                // `Replace` is the same change as `Add`.
                let replace = has_variable(target.node).then_some(()).and_then(|()| {
                    let fit = sums.replace.fit().filter(|fit| fit.scale != 0.0)?;
                    let gain = fit.gain - sums.shift;
                    Some((DependenceForm::Replace, gain, sums.own.fit()?.gain))
                });
                (add, replace)
            }
            Self::Groups { sums, .. } => {
                let gains = |form, scale: bool| {
                    group_gains(weights(&sums.groups, scale))
                        .map(|(gain, baseline)| (form, gain, baseline))
                };
                (
                    sums.forms
                        .has_offset()
                        .then(|| gains(DependenceForm::Entries, false))
                        .flatten(),
                    // To first order, the factor `1 + d` changes the root
                    // by `s * v * d`.
                    sums.forms
                        .has_scale()
                        .then(|| gains(DependenceForm::Scale, true))
                        .flatten(),
                )
            }
            Self::Pair { sums, .. } => (
                sums.fit()
                    .map(|fit| (DependenceForm::SharedEntries, fit.gain, fit.baseline)),
                None,
            ),
        };
        first.into_iter().chain(second)
    }

    /// Returns the new subexpression of a result of [Score::found] with
    /// the form, or `None` if the score has no result with the form or a
    /// constant has no exact value.
    fn replacement(&self, target: &Target<'_>, form: DependenceForm) -> Option<Node> {
        match (self, form) {
            (Self::Linear { value, sums, .. }, DependenceForm::Add) => {
                let fit = sums.add.fit()?;
                match constant_value(target.node) {
                    Some(c) => linear(c + fit.offset, fit.scale, value.expr()),
                    None => {
                        Some(target.node.clone() + linear(fit.offset, fit.scale, value.expr())?)
                    }
                }
            }
            (Self::Linear { value, sums, .. }, DependenceForm::Replace) => {
                let fit = sums.replace.fit()?;
                linear(fit.offset, fit.scale, value.expr())
            }
            // A variant with no sensitivity keeps the value of the
            // subexpression: its offset is 0 and its factor is 1.
            (Self::Groups { name, ty, sums, .. }, DependenceForm::Entries) => {
                let base = constant_value(target.node);
                let offsets = weights(&sums.groups, false);
                let embedding = embedding(name, ty, base.unwrap_or(0.0), offsets)?;
                Some(match base {
                    Some(_) => embedding,
                    None => target.node.clone() + embedding,
                })
            }
            (Self::Groups { name, ty, sums, .. }, DependenceForm::Scale) => {
                let factors = embedding(name, ty, 1.0, weights(&sums.groups, true))?;
                Some(target.node.clone() * factors)
            }
            (
                Self::Pair {
                    names, ty, sums, ..
                },
                DependenceForm::SharedEntries,
            ) => {
                // Each of the two embeddings gets half of the constant.
                let base = constant_value(target.node);
                let half = 0.5 * base.unwrap_or(0.0);
                let entries: Vec<Node> = sums
                    .fit()?
                    .entries
                    .iter()
                    .map(|entry| constant(half + entry))
                    .collect::<Option<_>>()?;
                let embed = |name: &str, entries: Vec<Node>| {
                    Node::from(
                        Embed::new(name, (*ty).clone(), entries)
                            .expect("there is one rational entry for each variant of the type"),
                    )
                };
                let sum = embed(names.0, entries.clone()) + embed(names.1, entries);
                Some(match base {
                    Some(_) => sum,
                    None => target.node.clone() + sum,
                })
            }
            // A score has no result with a form of a different score.
            (Self::Linear { .. }, _) | (Self::Groups { .. }, _) | (Self::Pair { .. }, _) => None,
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
        Regressor::CategoryPair(first, second) => {
            let column = |name: &'a String| {
                batch
                    .category_positions(name)
                    .ok_or_else(|| DependenceError::NoCategories { name: name.clone() })
            };
            let ((ty, first_positions), (second_ty, second_positions)) =
                (column(first)?, column(second)?);
            if ty != second_ty {
                return Err(DependenceError::DifferentTypes {
                    first: first.clone(),
                    second: second.clone(),
                });
            }
            Ok(Source::CategoryPair {
                names: (first, second),
                ty,
                positions: (first_positions, second_positions),
            })
        }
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
    let has_no_variable = |id: &NodeId| node(*id).is_some_and(|operand| !has_variable(operand));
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

/// Returns true if a factor for the node has the same effect as a factor
/// for the parent of the node.
fn same_scale_as_parent(expr: &Node, index: &NodeIndex, id: NodeId) -> bool {
    index
        .parent(id)
        .and_then(|parent| index.node(expr, parent))
        .is_some_and(|parent| match parent {
            Node::Unary(unary) => unary.op == UnaryOp::Negate,
            Node::Binary(binary) => matches!(binary.op, BinaryOp::Mul | BinaryOp::Div),
            _ => false,
        })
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
        Source::CategoryPair { names, .. } => matches!(
            target.node,
            Node::Embed(embed)
                if [names.0, names.1].contains(&embed.selector().ident())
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
/// changes. For [DependenceForm::Scale], the change of the value is
/// `v * d`, with one `d` for each variant. For
/// [DependenceForm::SharedEntries], the change of the value is the sum of
/// the entries of the two variants of a sample, and the entries are the
/// solution of one system of linear equations with one unknown for each
/// variant. One evaluation of the batch gives the sums for each pair of a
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
/// batch does not have the column of a regressor,
/// [DependenceError::DifferentTypes] if the two columns of a
/// [Regressor::CategoryPair] have different enumeration types, and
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
    // `distinct` is true if a target gets a score only for the forms that
    // have a different effect for it. A factor for a subexpression with
    // no variable is the same change as an offset.
    let target = |id: NodeId, distinct: bool| {
        index
            .node(expr, id)
            .map(|node| Target {
                id,
                node,
                additive: !(distinct && same_as_parent(expr, index, id)),
                scale: has_variable(node)
                    && !(distinct
                        && (same_scale_as_parent(expr, index, id)
                            || any_factor(node, &|factor| !has_variable(factor)))),
            })
            .ok_or(DependenceError::NoNode(id))
    };
    let targets: Vec<Target<'_>> = match &options.targets {
        Targets::Only(ids) => ids
            .iter()
            .map(|id| target(*id, false))
            .collect::<Result<_, _>>(),
        Targets::Distinct => index.ids().map(|id| target(id, true)).collect(),
    }?;
    let mut scores: Vec<(Target<'_>, Vec<Score<'_>>)> = targets
        .into_iter()
        .map(|target| {
            let scores = sources
                .iter()
                .filter(|(_, source)| !is_target(&target, source))
                .filter_map(|(regressor, source)| Score::new(&target, regressor, *source))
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
            let first = block.first_sample();
            for (target, scores) in &mut scores {
                if scores.is_empty() {
                    continue;
                }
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
                        } => sums.push_block(&rows, &positions[first..first + block.len()]),
                        Score::Pair {
                            positions, sums, ..
                        } => sums.push_block(
                            &rows,
                            &positions.0[first..first + block.len()],
                            &positions.1[first..first + block.len()],
                        ),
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
                score
                    .found(target)
                    .map(move |(form, gain, baseline)| (form, to_mean * gain, to_mean * baseline))
                    // The filter is before the new subexpression: most
                    // results have no advantage.
                    .filter(move |(_, predicted_gain, baseline_gain)| {
                        predicted_gain - baseline_gain > floor
                    })
                    .filter_map(move |(form, predicted_gain, baseline_gain)| {
                        Some(Dependence {
                            id: target.id,
                            regressor: regressor.clone(),
                            form,
                            predicted_gain,
                            baseline_gain,
                            samples,
                            proposal: Proposal {
                                path: index.path(target.id)?.clone(),
                                replacement: score.replacement(target, form)?,
                                kind: ProposalKind::Dependence { predicted_gain },
                            },
                        })
                    })
            })
        })
        .collect();
    found.sort_by(|a, b| b.predicted_gain.total_cmp(&a.predicted_gain));
    Ok(found)
}

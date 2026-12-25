//! The statistics of each node of an expression over a batch.
use crate::batch::Batch;
use crate::eval::Backward;
use crate::histogram::{BinnedMean, Histogram};
use crate::moments::Moments;
use crate::program::{ErrorKind, NodeValue, Op, Program, selected_operand};
use minicas_core::TyValue;
use minicas_core::ast::{BinaryOp, Node, NodeId, NodeIndex};
use std::collections::BTreeMap;

/// The function that gives the loss of one sample from its residual. The
/// residual is the target minus the value of the expression.
///
/// ```
/// # use minicas_stats::Loss;
/// assert_eq!(Loss::SquaredError.value(3.0), 4.5);
/// assert_eq!(Loss::AbsoluteError.value(-3.0), 3.0);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Loss {
    /// Half of the square of the residual.
    #[default]
    SquaredError,
    /// The absolute value of the residual.
    AbsoluteError,
}

impl Loss {
    /// Returns the loss for the residual.
    pub fn value(self, residual: f64) -> f64 {
        match self {
            Self::SquaredError => 0.5 * residual * residual,
            Self::AbsoluteError => residual.abs(),
        }
    }

    /// Returns the derivative of the loss with respect to the value of the
    /// expression. The absolute error has the derivative zero at a
    /// residual of zero.
    pub fn derivative(self, residual: f64) -> f64 {
        match self {
            Self::SquaredError => -residual,
            Self::AbsoluteError if residual == 0.0 => 0.0,
            Self::AbsoluteError => -residual.signum(),
        }
    }
}

/// The distinct real values that a node had. Two values are equal if
/// their floats are equal.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, Distinct, ExprStats, Loss};
/// let n: Node = "x - x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
/// let root = stats.node(stats.index().root()).unwrap();
/// assert_eq!(root.distinct(), Distinct::One(0.0));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub enum Distinct {
    /// The node had no real value.
    #[default]
    None,
    /// The node had this value each time.
    One(f64),
    /// The node had more than one value.
    Many,
}

impl Distinct {
    /// Returns the state after the node has the value.
    fn with(self, value: f64) -> Self {
        match self {
            Self::None => Self::One(value),
            Self::One(seen) if seen == value => Self::One(seen),
            Self::One(_) | Self::Many => Self::Many,
        }
    }

    /// Returns the state for the two sequences together.
    fn merge(self, other: &Self) -> Self {
        match other {
            Self::None => self,
            Self::One(value) => self.with(*value),
            Self::Many => Self::Many,
        }
    }
}

/// The sums for the covariance of the value of a node and the residual.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
struct Coupling {
    count: u64,
    sum_v: f64,
    sum_r: f64,
    sum_vr: f64,
    sum_vv: f64,
    sum_rr: f64,
}

impl Coupling {
    fn push(&mut self, v: f64, r: f64) {
        self.count += 1;
        self.sum_v += v;
        self.sum_r += r;
        self.sum_vr += v * r;
        self.sum_vv += v * v;
        self.sum_rr += r * r;
    }

    fn merge(&self, other: &Self) -> Self {
        Self {
            count: self.count + other.count,
            sum_v: self.sum_v + other.sum_v,
            sum_r: self.sum_r + other.sum_r,
            sum_vr: self.sum_vr + other.sum_vr,
            sum_vv: self.sum_vv + other.sum_vv,
            sum_rr: self.sum_rr + other.sum_rr,
        }
    }

    /// Returns the covariance, the variance of the value and the variance
    /// of the residual.
    fn moments(&self) -> Option<(f64, f64, f64)> {
        (self.count > 0).then(|| {
            let n = self.count as f64;
            let (mean_v, mean_r) = (self.sum_v / n, self.sum_r / n);
            (
                self.sum_vr / n - mean_v * mean_r,
                self.sum_vv / n - mean_v * mean_v,
                self.sum_rr / n - mean_r * mean_r,
            )
        })
    }
}

/// The best change to a node of the form `offset + scale * value`, from the
/// sums of a batch. See [NodeStats::affine_fit].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AffineFit {
    /// The constant to add to the node.
    pub offset: f64,
    /// The factor of the value of the node to add to the node. The node
    /// `v` becomes `offset + (1 + scale) * v`.
    pub scale: f64,
    /// The predicted decrease of the sum of the squares of the residuals.
    pub gain: f64,
}

/// The sums for the affine fit of a node. `s` is the sensitivity, `r` is
/// the residual and `v` is the value.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub(crate) struct AffineSums {
    ss: f64,
    ssv: f64,
    ssvv: f64,
    sr: f64,
    srv: f64,
}

impl AffineSums {
    /// Adds one sample.
    pub(crate) fn push(&mut self, s: f64, r: f64, v: f64) {
        self.ss += s * s;
        self.ssv += s * s * v;
        self.ssvv += s * s * v * v;
        self.sr += s * r;
        self.srv += s * r * v;
    }

    fn merge(&self, other: &Self) -> Self {
        Self {
            ss: self.ss + other.ss,
            ssv: self.ssv + other.ssv,
            ssvv: self.ssvv + other.ssvv,
            sr: self.sr + other.sr,
            srv: self.srv + other.srv,
        }
    }

    /// Returns the decrease of the sum of the squares of the residuals
    /// from the best offset with no scale, or `None` if no sample has a
    /// sensitivity.
    pub(crate) fn offset_gain(&self) -> Option<f64> {
        (self.ss > 0.0).then(|| self.sr * self.sr / self.ss)
    }

    /// Solves the least squares problem `r = s * (offset + scale * v)`.
    pub(crate) fn fit(&self) -> Option<AffineFit> {
        if self.ss <= 0.0 {
            return None;
        }
        let determinant = self.ss * self.ssvv - self.ssv * self.ssv;
        let fit = if determinant > 1e-9 * self.ss * self.ssvv {
            let offset = (self.sr * self.ssvv - self.srv * self.ssv) / determinant;
            let scale = (self.ss * self.srv - self.ssv * self.sr) / determinant;
            AffineFit {
                offset,
                scale,
                gain: offset * self.sr + scale * self.srv,
            }
        } else {
            // The value of the node does not change, so the scale has no
            // effect that the offset does not have.
            AffineFit {
                offset: self.sr / self.ss,
                scale: 0.0,
                gain: self.sr * self.sr / self.ss,
            }
        };
        (fit.offset.is_finite() && fit.scale.is_finite() && fit.gain.is_finite()).then_some(fit)
    }
}

/// The best change to a node of the form `offset + scale * value +
/// curvature * value^2`, from the sums of a batch. See
/// [NodeStats::quadratic_fit].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct QuadraticFit {
    /// The constant to add to the node.
    pub offset: f64,
    /// The factor of the value of the node to add to the node.
    pub scale: f64,
    /// The factor of the square of the value of the node to add to the
    /// node. The node `v` becomes `offset + (1 + scale) * v + curvature *
    /// v^2`.
    pub curvature: f64,
    /// The predicted decrease of the sum of the squares of the residuals.
    pub gain: f64,
    /// The part of the gain that the best change with no curvature does
    /// not give. It is not negative.
    pub curvature_gain: f64,
}

/// The smallest part of the square of the value that an offset and a scale
/// of the value do not explain, as a fraction of the sum of the squares. A
/// node with a smaller part gets no curvature.
const INDEPENDENT_FRACTION: f64 = 1e-9;

/// The smallest ratio of the standard deviation of the value of a node to
/// the magnitude of its mean for a scale and a curvature. A smaller
/// deviation is near the rounding error of the value.
const SMALLEST_RELATIVE_DEVIATION: f64 = 1e-9;

/// The sums for the quadratic fit of a node. `s` is the sensitivity, `r`
/// is the residual and `u` is the value minus the shift.
///
/// The sums of the powers of a value that is large or that changes little
/// lose most of their digits. The value of the first sample is near the
/// other values, so the sums of the powers of `u` keep their digits.
#[derive(Debug, Clone, Copy, PartialEq)]
struct QuadraticSums {
    shift: f64,
    /// The sum of `s^2 * u^k` for each `k` from 0 to 4.
    weights: [f64; 5],
    /// The sum of `s * r * u^k` for each `k` from 0 to 2.
    products: [f64; 3],
}

impl QuadraticSums {
    /// Returns empty sums around the shift.
    fn around(shift: f64) -> Self {
        Self {
            shift,
            weights: [0.0; 5],
            products: [0.0; 3],
        }
    }

    /// Adds one sample.
    fn push(&mut self, s: f64, r: f64, v: f64) {
        let u = v - self.shift;
        let (w, p, uu) = (s * s, s * r, u * u);
        self.weights
            .iter_mut()
            .zip([w, w * u, w * uu, w * uu * u, w * uu * uu])
            .for_each(|(sum, term)| *sum += term);
        self.products
            .iter_mut()
            .zip([p, p * u, p * uu])
            .for_each(|(sum, term)| *sum += term);
    }

    /// Returns the same sums around a different shift. The binomial
    /// expansion of `(u + d)^k` gives each new sum from the old sums.
    fn around_shift(&self, shift: f64) -> Self {
        let d = self.shift - shift;
        let [t0, t1, t2, t3, t4] = self.weights;
        let [q0, q1, q2] = self.products;
        Self {
            shift,
            weights: [
                t0,
                t1 + d * t0,
                t2 + d * (2.0 * t1 + d * t0),
                t3 + d * (3.0 * t2 + d * (3.0 * t1 + d * t0)),
                t4 + d * (4.0 * t3 + d * (6.0 * t2 + d * (4.0 * t1 + d * t0))),
            ],
            products: [q0, q1 + d * q0, q2 + d * (2.0 * q1 + d * q0)],
        }
    }

    /// Returns the sums of the two batches together, around the shift of
    /// `self`.
    fn merge(&self, other: &Self) -> Self {
        let other = other.around_shift(self.shift);
        Self {
            shift: self.shift,
            weights: std::array::from_fn(|k| self.weights[k] + other.weights[k]),
            products: std::array::from_fn(|k| self.products[k] + other.products[k]),
        }
    }

    /// Solves the least squares problem `r = s * (offset + scale * v +
    /// curvature * v^2)`.
    ///
    /// The solution uses the sums around the weighted mean of the value.
    /// There, the regressors 1 and `u` are orthogonal. The part of `u^2`
    /// that is orthogonal to the two is the third regressor. Each of the
    /// three regressors gives a part of the gain, and the limits are
    /// relative, so the scale of the value has no effect.
    fn fit(&self) -> Option<QuadraticFit> {
        let [total, first, ..] = self.weights;
        if total <= 0.0 {
            return None;
        }
        let mean = self.shift + first / total;
        let Self {
            weights: [t0, _, t2, t3, t4],
            products: [q0, q1, q2],
            ..
        } = self.around_shift(mean);

        let offset = q0 / t0;
        let offset_gain = q0 * offset;
        // `t2 / t0` is the weighted variance of the value. This limit is
        // lower than the limit of `AffineSums::fit`, because the sums
        // around the mean stay accurate for a small variance.
        let smallest_deviation = SMALLEST_RELATIVE_DEVIATION * mean;
        let fit = if t2 > smallest_deviation * smallest_deviation * t0 {
            let slope = q1 / t2;
            let affine_gain = offset_gain + q1 * slope;
            // The regressor `u^2 - beta * u - gamma` is orthogonal to 1
            // and to `u`.
            let (beta, gamma) = (t3 / t2, t2 / t0);
            let norm = t4 - beta * t3 - gamma * t2;
            let product = q2 - beta * q1 - gamma * q0;
            // If the node has only two values, a square adds nothing to
            // an offset and a scale.
            let curvature = if norm > INDEPENDENT_FRACTION * t4 {
                product / norm
            } else {
                0.0
            };
            let curvature_gain = product * curvature;
            // The coefficients of the powers of `u`, and then of the
            // powers of the value `u + mean`.
            let (constant, linear) = (offset - curvature * gamma, slope - curvature * beta);
            QuadraticFit {
                offset: constant - linear * mean + curvature * mean * mean,
                scale: linear - 2.0 * curvature * mean,
                curvature,
                gain: affine_gain + curvature_gain,
                curvature_gain,
            }
        } else {
            // The value of the node does not change, so the scale and the
            // curvature have no effect that the offset does not have.
            QuadraticFit {
                offset,
                scale: 0.0,
                curvature: 0.0,
                gain: offset_gain,
                curvature_gain: 0.0,
            }
        };
        [fit.offset, fit.scale, fit.curvature, fit.gain]
            .iter()
            .all(|x| x.is_finite())
            .then_some(fit)
    }
}

/// The statistics of one node of an expression over a batch.
///
/// Get the statistics of a node from [ExprStats::node].
#[derive(Debug, Clone, PartialEq, Default)]
pub struct NodeStats {
    samples: u64,
    reached: u64,
    errors: BTreeMap<ErrorKind, u64>,
    propagated_errors: u64,
    distinct: Distinct,
    values: Moments,
    histogram: Histogram,
    zeros: u64,
    negatives: u64,
    integers: u64,
    bools: u64,
    truths: u64,
    margin: Moments,
    selection: Vec<u64>,
    sensitivity: Moments,
    gradient: Moments,
    gradient_abs_sum: f64,
    gradient_value_sum: f64,
    coupling: Coupling,
    binned_residual: BinnedMean,
    affine: AffineSums,
    /// The sums for the quadratic fit, after the first sample that has a
    /// sensitivity and a residual.
    quadratic: Option<QuadraticSums>,
    cancellation: Moments,
    rounding: Moments,
}

/// What one sample gives to the statistics of one node.
struct NodeView {
    op: Op,
    value: NodeValue<f64>,
    /// The values of the operands of a binary operation, if the two are
    /// real numbers.
    operands: Option<(f64, f64)>,
    /// The operand that a piecewise function or an embedding selects.
    selected: Option<usize>,
    sensitivity: Option<f64>,
    rounding: Option<f64>,
    residual: Option<f64>,
    loss: Loss,
}

impl NodeStats {
    /// Returns empty statistics for a node with the operator and the
    /// number of operands.
    fn new(op: Op, operand_count: usize) -> Self {
        Self {
            selection: match op {
                Op::Binary(BinaryOp::Min | BinaryOp::Max) => vec![0; 2],
                // One count for each branch and one for the otherwise
                // value.
                Op::Piecewise => vec![0; operand_count / 2 + 1],
                // One count for each entry.
                Op::Embed(_) => vec![0; operand_count],
                _ => Vec::new(),
            },
            ..Self::default()
        }
    }

    /// Adds one sample to the statistics.
    fn observe(&mut self, view: &NodeView) {
        self.samples += 1;
        let value = match view.value {
            NodeValue::NotReached => return,
            NodeValue::Error { kind, origin } => {
                self.reached += 1;
                if origin {
                    *self.errors.entry(kind).or_default() += 1;
                } else {
                    self.propagated_errors += 1;
                }
                return;
            }
            NodeValue::Bool(b) => {
                self.bools += 1;
                self.truths += u64::from(b);
                None
            }
            // A variant has no numeric statistics. The node counts as
            // reached.
            NodeValue::Variant(_) => None,
            NodeValue::Real(v) => {
                self.values.push(v);
                self.histogram.push(v);
                self.zeros += u64::from(v == 0.0);
                self.negatives += u64::from(v < 0.0);
                self.integers += u64::from(v.fract() == 0.0);
                self.distinct = self.distinct.with(v);
                Some(v)
            }
        };
        self.reached += 1;

        match (view.op, view.operands) {
            (Op::Binary(BinaryOp::Cmp(_)), Some((a, b))) => {
                self.margin.push(a - b);
            }
            (Op::Binary(BinaryOp::Add | BinaryOp::Sub), Some((a, b))) => {
                let magnitude = a.abs() + b.abs();
                // A sum or a difference of floats is zero only if the
                // operands cancel exactly. That result has no rounding
                // error.
                if let Some(v) = value.filter(|v| *v != 0.0 && magnitude > 0.0) {
                    self.cancellation.push(v.abs() / magnitude);
                }
            }
            (Op::Binary(BinaryOp::Min), Some((a, b))) => {
                self.select(usize::from(a > b));
            }
            (Op::Binary(BinaryOp::Max), Some((a, b))) => {
                self.select(usize::from(a < b));
            }
            (Op::Piecewise, _) => {
                if let Some(operand) = view.selected {
                    self.select(operand / 2);
                }
            }
            (Op::Embed(_), _) => {
                if let Some(entry) = view.selected {
                    self.select(entry);
                }
            }
            _ => {}
        }

        let Some(v) = value else {
            return;
        };
        if let Some(error) = view.rounding.filter(|_| v != 0.0) {
            self.rounding.push(error / v.abs());
        }
        if let Some(r) = view.residual {
            self.coupling.push(v, r);
            self.binned_residual.push(v, r);
        }
        if let Some(s) = view.sensitivity {
            self.sensitivity.push(s);
            if let Some(r) = view.residual {
                let g = view.loss.derivative(r) * s;
                self.gradient.push(g);
                self.gradient_abs_sum += g.abs();
                self.gradient_value_sum += g * v;
                self.affine.push(s, r, v);
                self.quadratic
                    .get_or_insert_with(|| QuadraticSums::around(v))
                    .push(s, r, v);
            }
        }
    }

    /// Counts one selection of the operand or branch.
    fn select(&mut self, choice: usize) {
        if let Some(count) = self.selection.get_mut(choice) {
            *count += 1;
        }
    }

    /// Returns the statistics of the two batches together.
    fn merge(self, other: &Self) -> Self {
        let mut errors = self.errors;
        other
            .errors
            .iter()
            .for_each(|(kind, n)| *errors.entry(*kind).or_default() += n);
        Self {
            samples: self.samples + other.samples,
            reached: self.reached + other.reached,
            errors,
            propagated_errors: self.propagated_errors + other.propagated_errors,
            distinct: self.distinct.merge(&other.distinct),
            values: self.values.merge(&other.values),
            histogram: self.histogram.merge(&other.histogram),
            zeros: self.zeros + other.zeros,
            negatives: self.negatives + other.negatives,
            integers: self.integers + other.integers,
            bools: self.bools + other.bools,
            truths: self.truths + other.truths,
            margin: self.margin.merge(&other.margin),
            selection: self
                .selection
                .iter()
                .zip(&other.selection)
                .map(|(a, b)| a + b)
                .collect(),
            sensitivity: self.sensitivity.merge(&other.sensitivity),
            gradient: self.gradient.merge(&other.gradient),
            gradient_abs_sum: self.gradient_abs_sum + other.gradient_abs_sum,
            gradient_value_sum: self.gradient_value_sum + other.gradient_value_sum,
            coupling: self.coupling.merge(&other.coupling),
            binned_residual: self.binned_residual.merge(&other.binned_residual),
            affine: self.affine.merge(&other.affine),
            quadratic: match (self.quadratic, other.quadratic) {
                (Some(a), Some(b)) => Some(a.merge(&b)),
                (a, b) => a.or(b),
            },
            cancellation: self.cancellation.merge(&other.cancellation),
            rounding: self.rounding.merge(&other.rounding),
        }
    }

    /// Returns the number of samples in the batch.
    pub fn samples(&self) -> u64 {
        self.samples
    }

    /// Returns the number of samples that evaluated the node. The count
    /// includes the samples for which the node has an error.
    pub fn reached(&self) -> u64 {
        self.reached
    }

    /// Returns an iterator over the kinds of error that start at this node
    /// and the number of samples with each. An error that comes from an
    /// operand is not in this list. See [NodeStats::propagated_errors].
    pub fn errors(&self) -> impl Iterator<Item = (ErrorKind, u64)> {
        self.errors.iter().map(|(kind, n)| (*kind, *n))
    }

    /// Returns the number of samples for which the node has an error.
    pub fn error_count(&self) -> u64 {
        self.errors.values().sum::<u64>() + self.propagated_errors
    }

    /// Returns the number of samples for which the node has an error that
    /// comes from one of its operands.
    pub fn propagated_errors(&self) -> u64 {
        self.propagated_errors
    }

    /// Returns the distinct real values of the node.
    pub fn distinct(&self) -> Distinct {
        self.distinct
    }

    /// Returns the moments of the real values of the node.
    pub fn values(&self) -> &Moments {
        &self.values
    }

    /// Returns the histogram of the real values of the node.
    pub fn histogram(&self) -> &Histogram {
        &self.histogram
    }

    /// Returns the number of real values that are zero.
    pub fn zeros(&self) -> u64 {
        self.zeros
    }

    /// Returns the number of real values that are negative.
    pub fn negatives(&self) -> u64 {
        self.negatives
    }

    /// Returns the number of real values that are integers.
    pub fn integers(&self) -> u64 {
        self.integers
    }

    /// Returns the fraction of the boolean values of the node that are
    /// true, or `None` if the node had no boolean value.
    pub fn truth_rate(&self) -> Option<f64> {
        (self.bools > 0).then(|| self.truths as f64 / self.bools as f64)
    }

    /// Returns the moments of the left operand minus the right operand,
    /// for a comparison of two real numbers. The moments are empty for
    /// other nodes.
    pub fn margin(&self) -> &Moments {
        &self.margin
    }

    /// Returns the number of samples that selected each operand or branch.
    /// `min` and `max` have one count for the left operand and one for the
    /// right operand. A tie selects the left operand. A piecewise function
    /// has one count for each branch, then one for the otherwise value. An
    /// embedding has one count for each entry, in the order of its
    /// enumeration type. The slice is empty for other nodes.
    pub fn selection(&self) -> &[u64] {
        &self.selection
    }

    /// Returns the moments of the sensitivity: the derivative of the root
    /// with respect to the node. A sample has no sensitivity if the node
    /// or the root has no real value, or if the node changes the root only
    /// through a condition.
    pub fn sensitivity(&self) -> &Moments {
        &self.sensitivity
    }

    /// Returns the moments of the gradient: the derivative of the loss
    /// with respect to the node. The moments are empty if the batch has no
    /// targets. The mean is the gradient for a gradient method, and
    /// [Moments::sum_of_squares] is the diagonal of the Fisher matrix.
    pub fn gradient(&self) -> &Moments {
        &self.gradient
    }

    /// Returns the mean of the absolute value of the gradient, or `None`
    /// if the node has no gradient.
    pub fn mean_abs_gradient(&self) -> Option<f64> {
        (self.gradient.count() > 0).then(|| self.gradient_abs_sum / self.gradient.count() as f64)
    }

    /// Returns the mean of the gradient times the value of the node, or
    /// `None` if the node has no gradient. This is the first-order effect
    /// on the loss of a scale of the node.
    pub fn mean_gradient_times_value(&self) -> Option<f64> {
        (self.gradient.count() > 0).then(|| self.gradient_value_sum / self.gradient.count() as f64)
    }

    /// Returns the ratio of the mean of the gradient to its standard
    /// error. A magnitude below 2 means that the sign of the mean is not
    /// reliable. Returns `None` if the gradient has no variance.
    pub fn gradient_signal_to_noise(&self) -> Option<f64> {
        let (mean, deviation) = (self.gradient.mean()?, self.gradient.std_dev()?);
        (deviation > 0.0).then(|| mean / (deviation / (self.gradient.count() as f64).sqrt()))
    }

    /// Returns the covariance of the value of the node and the residual,
    /// or `None` if no sample has the two.
    pub fn residual_covariance(&self) -> Option<f64> {
        self.coupling.moments().map(|(covariance, _, _)| covariance)
    }

    /// Returns the correlation of the value of the node and the residual,
    /// or `None` if the value or the residual has no variance.
    pub fn residual_correlation(&self) -> Option<f64> {
        self.coupling
            .moments()
            .filter(|(_, var_v, var_r)| *var_v > 0.0 && *var_r > 0.0)
            .map(|(covariance, var_v, var_r)| covariance / (var_v * var_r).sqrt())
    }

    /// Returns the mean residual for each range of the value of the node.
    pub fn binned_residual(&self) -> &BinnedMean {
        &self.binned_residual
    }

    /// Returns the change `offset + scale * value` to the node that gives
    /// the largest decrease of the squared error, to first order. A change
    /// `d` to the node changes the root by the sensitivity times `d`. The
    /// fit is the least squares solution for the residuals.
    ///
    /// Returns `None` if the node has no sensitivity or the batch has no
    /// targets.
    pub fn affine_fit(&self) -> Option<AffineFit> {
        self.affine.fit()
    }

    /// Returns the change `offset + scale * value + curvature * value^2`
    /// to the node that gives the largest decrease of the squared error,
    /// to first order. See [NodeStats::affine_fit].
    ///
    /// [QuadraticFit::curvature_gain] is the gain that an offset and a
    /// scale do not give. It is large at a node whose value has the wrong
    /// shape. After a fit of the constants, the gain of
    /// [NodeStats::affine_fit] is zero at a node whose parent has an
    /// offset and a scale, and the curvature gain is not.
    ///
    /// The curvature is zero if the node has fewer than three values.
    ///
    /// The fit stays accurate for a value that is large and changes
    /// little. For such a node, [NodeStats::affine_fit] returns only an
    /// offset, and this fit also has a scale. The curvature gain is
    /// always the gain that the best offset and scale do not give.
    ///
    /// Returns `None` if the node has no sensitivity or the batch has no
    /// targets.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, ExprStats, Loss};
    /// let n: Node = "x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![-2.0, -1.0, 0.0, 1.0, 3.0])])
    ///     .unwrap()
    ///     .with_targets(vec![5.0, 2.0, 1.0, 2.0, 10.0])
    ///     .unwrap();
    /// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
    /// // The target is x^2 + 1, so the node `x` becomes 1 + (1 - 1) * x +
    /// // x^2.
    /// let fit = stats.node(stats.index().root()).unwrap().quadratic_fit().unwrap();
    /// assert!((fit.offset - 1.0).abs() < 1e-9);
    /// assert!((fit.scale + 1.0).abs() < 1e-9);
    /// assert!((fit.curvature - 1.0).abs() < 1e-9);
    /// assert!(fit.curvature_gain > 0.0);
    /// ```
    pub fn quadratic_fit(&self) -> Option<QuadraticFit> {
        self.quadratic.as_ref().and_then(QuadraticSums::fit)
    }

    /// Returns the moments of the cancellation ratio `|a + b| / (|a| +
    /// |b|)` of a sum, or `|a - b| / (|a| + |b|)` of a difference. A ratio
    /// near zero means that the operands cancel and the result has few
    /// correct digits. A sample with a result of exactly zero is not
    /// counted. The moments are empty for
    /// other nodes.
    pub fn cancellation(&self) -> &Moments {
        &self.cancellation
    }

    /// Returns the moments of the estimate of the relative rounding error
    /// of the node. Each arithmetic operation adds one unit in the last
    /// place of an `f64` and passes on the errors of its operands.
    pub fn rounding_error(&self) -> &Moments {
        &self.rounding
    }
}

/// An error from [ExprStats::merge].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, thiserror::Error)]
pub enum MergeError {
    /// The two statistics are for different expressions.
    #[error("the statistics are for different expressions")]
    ExpressionMismatch,
    /// The two statistics use different loss functions.
    #[error("the statistics use different loss functions")]
    LossMismatch,
}

/// The statistics of each node of one expression over a batch.
///
/// [ExprStats::collect] evaluates the expression with `f64` floats, with
/// the rules of [Evaluator](crate::Evaluator): a sample adds to the
/// statistics of the nodes that it reaches, and a result that is too large
/// for a float is an overflow error.
///
/// The statistics are valid for the expression that they were collected
/// from. [ExprStats::describes] detects a change to the expression.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, ExprStats, Loss};
/// let n: Node = "{2x if x > 0; otherwise 0}".parse().unwrap();
/// let batch = Batch::new([("x", vec![-1.0, 1.0, 2.0, 3.0])])
///     .unwrap()
///     .with_targets(vec![0.0, 3.0, 6.0, 9.0])
///     .unwrap();
/// let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
///
/// // The root: three samples select the branch, and one selects the
/// // otherwise value.
/// let root = stats.node(stats.index().root()).unwrap();
/// assert_eq!(root.selection(), &[3, 1]);
/// assert_eq!(root.values().mean(), Some(3.0));
///
/// // The condition `x > 0`.
/// let condition = stats.node(stats.index().id_at([1]).unwrap()).unwrap();
/// assert_eq!(condition.truth_rate(), Some(0.75));
///
/// // The constant 2 in `2x`: the gradient is negative, so a larger
/// // constant decreases the loss.
/// let two = stats.node(stats.index().id_at([0, 0]).unwrap()).unwrap();
/// assert_eq!(two.reached(), 3);
/// assert!(two.gradient().mean().unwrap() < 0.0);
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct ExprStats {
    program: Program,
    nodes: Vec<NodeStats>,
    loss: Loss,
    samples: u64,
    /// The moments of the loss of the samples that have a residual.
    losses: Moments,
}

impl ExprStats {
    /// Adds one sample to the statistics. `rounding` holds the estimate
    /// of the absolute rounding error of each node for the sample.
    fn observe(&mut self, sample: &Backward<'_, f64>, rounding: &[Option<f64>]) {
        self.samples += 1;
        let residual = sample.residual();
        if let Some(residual) = residual {
            self.losses.push(self.loss.value(residual));
        }
        let (program, loss) = (&self.program, self.loss);
        let (values, sensitivities) = (sample.values(), sample.sensitivities());
        self.nodes
            .iter_mut()
            .zip(program.ops())
            .for_each(|(node, (id, op))| {
                node.observe(&NodeView {
                    op,
                    value: values[id.index()],
                    operands: program.real_operands(id, values),
                    selected: match op {
                        Op::Piecewise => selected_operand(program.operands(id, values)),
                        // The selected entry is the one entry that the
                        // evaluation reached.
                        Op::Embed(_) => program
                            .operands(id, values)
                            .position(|entry| !matches!(entry, NodeValue::NotReached)),
                        _ => None,
                    },
                    sensitivity: sensitivities[id.index()],
                    rounding: rounding[id.index()],
                    residual,
                    loss,
                });
            });
    }

    /// Evaluates the expression for each sample of the batch with `f64`
    /// floats and returns the statistics of each node.
    ///
    /// A sample for which the expression has an error adds to the error
    /// counts and to the statistics of the nodes that have a value. If the
    /// batch has no targets, the statistics have no residuals and no
    /// gradients.
    pub fn collect(expr: &Node, batch: &Batch, loss: Loss) -> Self {
        let program = Program::new(expr);
        let constants: Vec<f64> = program
            .constants(expr)
            .expect("the program is the program of the expression");
        let mut stats = Self {
            nodes: program
                .ops()
                .map(|(id, op)| NodeStats::new(op, program.index().children(id).len()))
                .collect(),
            // The evaluator borrows `program`, and the statistics own
            // their program.
            program: program.clone(),
            loss,
            samples: 0,
            losses: Moments::default(),
        };
        let mut evaluator = program.evaluator::<f64>(batch);
        let mut rounding = vec![None; program.index().node_count()];
        // The loop adds each sample to the statistics.
        for row in 0..batch.sample_count() {
            let sample = evaluator
                .forward(row, &constants)
                .expect("the evaluator has the row and the constants of the program")
                .backward();
            program.rounding(sample.values(), &mut rounding);
            stats.observe(&sample, &rounding);
        }
        stats
    }

    /// Returns the statistics of the two batches together.
    ///
    /// # Errors
    ///
    /// Returns [MergeError::ExpressionMismatch] if the statistics are for
    /// different expressions, and [MergeError::LossMismatch] if they use
    /// different loss functions.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, ExprStats, Loss};
    /// let n: Node = "x + 1".parse().unwrap();
    /// let collect = |xs: Vec<f64>| {
    ///     ExprStats::collect(&n, &Batch::new([("x", xs)]).unwrap(), Loss::SquaredError)
    /// };
    /// let merged = collect(vec![1.0, 2.0]).merge(&collect(vec![3.0])).unwrap();
    /// assert_eq!(merged.sample_count(), 3);
    /// let root = merged.node(merged.index().root()).unwrap();
    /// assert_eq!(root.values().mean(), Some(3.0));
    /// ```
    pub fn merge(self, other: &Self) -> Result<Self, MergeError> {
        // The index also compares the constants. Equal programs can have
        // different constants.
        if self.program.index() != other.program.index() {
            return Err(MergeError::ExpressionMismatch);
        }
        if self.loss != other.loss {
            return Err(MergeError::LossMismatch);
        }
        Ok(Self {
            nodes: self
                .nodes
                .into_iter()
                .zip(&other.nodes)
                .map(|(a, b)| a.merge(b))
                .collect(),
            samples: self.samples + other.samples,
            losses: self.losses.merge(&other.losses),
            program: self.program,
            loss: self.loss,
        })
    }

    /// Returns the index of the nodes of the expression.
    pub fn index(&self) -> &NodeIndex {
        self.program.index()
    }

    /// Returns the operator of each node.
    pub(crate) fn program(&self) -> &Program {
        &self.program
    }

    /// Returns true if the statistics were collected from an expression
    /// equal to `expr`.
    pub fn describes(&self, expr: &Node) -> bool {
        self.program.index().describes(expr)
    }

    /// Returns the statistics of the node, or `None` if the expression has
    /// no node with the identifier.
    pub fn node(&self, id: NodeId) -> Option<&NodeStats> {
        self.nodes.get(id.index())
    }

    /// Returns an iterator over the identifier and the statistics of each
    /// node, in pre-order.
    pub fn iter(&self) -> impl Iterator<Item = (NodeId, &NodeStats)> {
        self.program.index().ids().zip(&self.nodes)
    }

    /// Returns the loss function.
    pub fn loss(&self) -> Loss {
        self.loss
    }

    /// Returns the number of samples.
    pub fn sample_count(&self) -> u64 {
        self.samples
    }

    /// Returns the number of samples that have a residual: the batch has a
    /// target and the expression has a real value.
    pub fn residual_count(&self) -> u64 {
        self.losses.count()
    }

    /// Returns the mean loss of the samples that have a residual, or
    /// `None` if no sample has a residual.
    pub fn mean_loss(&self) -> Option<f64> {
        self.losses.mean()
    }
}

/// Returns the range of the values of the expression when each variable is
/// in the range of its column in the batch. The range comes from interval
/// evaluation, so it contains all values of the expression, and it can be
/// wider than the range of the values in the batch.
///
/// Returns `None` if the batch has no samples, or if the interval
/// evaluation has an error or gives more than one interval.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, interval_range};
/// let n: Node = "x - x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 3.0])]).unwrap();
/// // The values in the batch are all zero. Interval evaluation does not
/// // know that the two operands are equal.
/// assert_eq!(interval_range(&n, &batch), Some((-2.0, 2.0)));
/// ```
pub fn interval_range(expr: &Node, batch: &Batch) -> Option<(f64, f64)> {
    let bound = |x: f64| TyValue::try_from(x).ok();
    let ctx: Vec<(&str, (TyValue, TyValue))> = batch
        .names()
        .map(|name| {
            let moments: Moments = batch.column(name)?.iter().copied().collect();
            Some((name, (bound(moments.min()?)?, bound(moments.max()?)?)))
        })
        .collect::<Option<_>>()?;
    if ctx.is_empty() {
        return None;
    }
    // An error means that the range is not known. The caller needs no
    // other detail.
    let intervals = expr
        .eval_interval(&ctx)
        .ok()?
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    match intervals.as_slice() {
        [(lower, upper)] => lower.to_f64().zip(upper.to_f64()),
        _ => None,
    }
}

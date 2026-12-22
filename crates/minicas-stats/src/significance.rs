//! The uncertainty of the fitted constants of an expression, and the
//! replacement of a constant with a simple number.

use crate::batch::Batch;
use crate::fit::{
    FitError, FitOptions, Parameter, Parameters, evaluation_of, fit_constants, fittable, slots,
    solve,
};
use crate::float::Float;
use crate::stats::Loss;
use crate::strategy::simplest_fraction;
use crate::trace::BatchTrace;
use minicas_core::TyValue;
use minicas_core::ast::{Node, NodeId};
use std::borrow::Cow;

/// The uncertainty of one fitted constant. See [constant_significance].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ConstantSignificance {
    /// The identifier of the constant.
    pub id: NodeId,
    /// The value of the constant in the expression.
    pub value: f64,
    /// The value of the constant that gives the smallest loss, to first
    /// order, if each other parameter also changes. It is equal to
    /// `value` after a fit that converged.
    pub estimate: f64,
    /// The standard error of the estimate, for residuals that are
    /// independent and have the same variance. `None` if the batch does
    /// not identify the constant: the constant has no effect, or a change
    /// of other parameters has the same effect. `None` also if the batch
    /// has no more samples than parameters.
    pub standard_error: Option<f64>,
    /// The second derivative of the mean loss with respect to the
    /// constant, if each other parameter changes to keep the loss small.
    /// Zero if the batch does not identify the constant.
    curvature: f64,
}

impl ConstantSignificance {
    /// Returns the predicted increase of the mean squared-error loss, from
    /// its smallest value, if the constant has the given value and the
    /// fit changes each other parameter. The prediction is exact if the
    /// expression is a linear function of the parameters.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, BatchTrace, Parameters, constant_significance};
    /// let n: Node = "2 * x + 1".parse().unwrap();
    /// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0])])
    ///     .unwrap()
    ///     .with_targets(vec![1.1, 2.9, 5.1, 6.9])
    ///     .unwrap();
    /// let trace = BatchTrace::collect(&n, &batch);
    /// let found = constant_significance(&trace, &Parameters::Constants).unwrap();
    /// // The slope 0 is a much worse fit than the slope 2.
    /// assert!(found[0].predicted_increase(0.0) > 100.0 * found[0].predicted_increase(2.0));
    /// ```
    pub fn predicted_increase(&self, value: f64) -> f64 {
        let change = value - self.estimate;
        0.5 * self.curvature * change * change
    }

    /// Returns the distance of the given value from the estimate, in
    /// standard errors. A value of the constant with a score below 2 is
    /// in agreement with the batch. Returns `None` if the constant has no
    /// standard error. The score is infinite if the fit has no error and
    /// the value is not the estimate.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, BatchTrace, Parameters, constant_significance};
    /// let n: Node = "2 * x + 1".parse().unwrap();
    /// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0])])
    ///     .unwrap()
    ///     .with_targets(vec![1.1, 2.9, 5.1, 6.9])
    ///     .unwrap();
    /// let trace = BatchTrace::collect(&n, &batch);
    /// let found = constant_significance(&trace, &Parameters::Constants).unwrap();
    /// assert!(found[0].z_score(2.0).unwrap() < 2.0);
    /// assert!(found[0].z_score(0.0).unwrap() > 10.0);
    /// ```
    pub fn z_score(&self, value: f64) -> Option<f64> {
        let distance = (value - self.estimate).abs();
        self.standard_error.map(|error| {
            if distance == 0.0 {
                0.0
            } else {
                distance / error
            }
        })
    }
}

/// A small number that is added to the diagonal of the scaled matrix
/// `J^T J`. With it, a redundant direction gives a very large variance
/// and not a singular matrix.
const RIDGE: f64 = 1e-12;

/// A variance of a scaled parameter above this value shows a redundant
/// direction: the batch does not identify the parameter.
const UNIDENTIFIED_VARIANCE: f64 = 1e9;

/// Returns the uncertainty of each parameter: how well the batch
/// determines the value of each fitted constant.
///
/// The function uses the model of the Gauss-Newton method: the expression
/// as a linear function of the parameters near their values. In this
/// model, the loss is a quadratic function of the parameters. The
/// function gives, for each constant, the value with the smallest loss and
/// the increase of the loss for a different value, if each other
/// parameter changes to keep the loss small. It needs one evaluation of
/// the batch, which the trace holds.
///
/// A constant with [ConstantSignificance::z_score] below 2 for the value
/// 0 or 1 is a constant that the expression possibly does not need. See
/// [snap_constants], which measures the loss.
///
/// The scale of a parameter has no effect: each parameter is the value of
/// its constant.
///
/// # Errors
///
/// Returns [FitError::NoTargets] if the batch has no targets,
/// [FitError::NoResiduals] if the expression has no real value for any
/// sample, and the errors of the parameters that
/// [fit_constants](crate::fit_constants) lists.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, BatchTrace, Parameters, constant_significance};
/// // The targets are 2x with a small error, so the offset is not
/// // different from 0.
/// let n: Node = "2 * x + 0.01".parse().unwrap();
/// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0, 4.0])])
///     .unwrap()
///     .with_targets(vec![0.1, 1.9, 4.0, 6.1, 7.9])
///     .unwrap();
/// let trace = BatchTrace::collect(&n, &batch);
/// let found = constant_significance(&trace, &Parameters::Constants).unwrap();
/// let (slope, offset) = (found[0], found[1]);
/// assert!(slope.z_score(0.0).unwrap() > 10.0);
/// assert!(offset.z_score(0.0).unwrap() < 2.0);
/// ```
pub fn constant_significance<F: Float>(
    trace: &BatchTrace<'_, F>,
    parameters: &Parameters,
) -> Result<Vec<ConstantSignificance>, FitError> {
    if trace.batch().targets().is_none() {
        return Err(FitError::NoTargets);
    }
    let constants: Vec<f64> = trace.constants().iter().map(|c| c.to_f64()).collect();
    let parameters = match parameters {
        Parameters::Constants => Cow::Borrowed(parameters),
        Parameters::Only(only) => Cow::Owned(Parameters::Only(
            only.iter().map(|p| Parameter::linear(p.id)).collect(),
        )),
    };
    let slots = slots(trace.program(), &constants, &parameters)?;
    let sums = evaluation_of(trace, &slots);
    if sums.count == 0 {
        return Err(FitError::NoResiduals);
    }
    // The parameters that have an effect, each with the square root of its
    // diagonal. The system uses parameters that are scaled to a diagonal
    // of 1, so the result does not depend on their units.
    let active: Vec<(usize, f64)> = sums
        .jtj
        .iter()
        .enumerate()
        .filter(|(i, row)| row[*i] > 0.0)
        .map(|(i, row)| (i, row[i].sqrt()))
        .collect();
    // Solves the scaled system for the right-hand side that `rhs` gives
    // for each position in `active`.
    let solve_for = |rhs: &dyn Fn(usize) -> f64| -> Option<Vec<f64>> {
        solve(
            active
                .iter()
                .enumerate()
                .map(|(row, (i, di))| {
                    active
                        .iter()
                        .enumerate()
                        .map(|(column, (j, dj))| {
                            let ridge = if row == column { RIDGE } else { 0.0 };
                            sums.jtj[*i][*j] / (di * dj) + ridge
                        })
                        .chain([rhs(row)])
                        .collect()
                })
                .collect(),
        )
    };
    // The step of the scaled parameters to the smallest loss, and the
    // diagonal of the inverse of the scaled matrix.
    let step = solve_for(&|row| sums.jtr[active[row].0] / active[row].1);
    let variances: Option<Vec<f64>> = (0..active.len())
        .map(|position| {
            solve_for(&|row| if row == position { 1.0 } else { 0.0 }).map(|column| column[position])
        })
        .collect();
    let (Some(step), Some(variances)) = (step, variances) else {
        // The ridge makes the matrix positive definite, so the system has
        // a solution, but for a rounding error. Then no constant is
        // identified.
        return Ok(slots
            .iter()
            .map(|slot| unidentified(slot.id, constants[slot.position]))
            .collect());
    };
    // The decrease of the sum of the squares at the smallest loss is the
    // product of the step and the gradient.
    let decrease: f64 = active
        .iter()
        .zip(&step)
        .map(|((i, d), x)| x * sums.jtr[*i] / d)
        .sum();
    let smallest = (sums.sum_of_squares - decrease).max(0.0);
    let free = sums.count.checked_sub(active.len()).filter(|n| *n > 0);
    let count = sums.count as f64;
    let mut found: Vec<ConstantSignificance> = slots
        .iter()
        .map(|slot| unidentified(slot.id, constants[slot.position]))
        .collect();
    active
        .iter()
        .zip(step.iter().zip(&variances))
        .filter(|(_, (_, variance))| **variance > 0.0 && **variance < UNIDENTIFIED_VARIANCE)
        .for_each(|((i, d), (x, variance))| {
            // The variance of the parameter, for residuals with the
            // variance 1.
            let variance = variance / (d * d);
            let item = &mut found[*i];
            item.estimate = item.value + x / d;
            item.standard_error = free.map(|free| (smallest / free as f64 * variance).sqrt());
            // The sum of the squares increases by the square of the change
            // divided by the variance. The loss is half of the mean.
            item.curvature = 2.0 * Loss::SquaredError.value(1.0) / (variance * count);
        });
    Ok(found)
}

/// Returns the item of a constant that the batch does not identify.
fn unidentified(id: NodeId, value: f64) -> ConstantSignificance {
    ConstantSignificance {
        id,
        value,
        estimate: value,
        standard_error: None,
        curvature: 0.0,
    }
}

/// The increase of the loss that [snap_constants] accepts, as a fraction
/// of the initial loss.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SnapLimit {
    /// The increase of the loss from a change of one constant by this
    /// number of standard errors: the square of the number divided by
    /// `n - k`, for `n` samples with a residual and `k` constants that can
    /// change. The limit is smaller for a larger batch, because a larger
    /// batch determines each constant better.
    ///
    /// With 2, a constant gets a simple number that is in agreement with
    /// the batch. The fraction is 1 percent for 400 samples and 4 percent
    /// for 100 samples. If the batch has no more samples than constants,
    /// `n - k` is 1.
    StandardErrors(f64),
    /// This fraction of the initial loss, for each number of samples.
    RelativeIncrease(f64),
}

impl Default for SnapLimit {
    fn default() -> Self {
        Self::StandardErrors(2.0)
    }
}

impl SnapLimit {
    /// Returns the limit as a fraction of the initial loss, for `samples`
    /// samples with a residual and `parameters` constants that can
    /// change.
    ///
    /// ```
    /// # use minicas_stats::SnapLimit;
    /// assert_eq!(SnapLimit::StandardErrors(2.0).relative_increase(403, 3), 0.01);
    /// assert_eq!(SnapLimit::RelativeIncrease(0.05).relative_increase(403, 3), 0.05);
    /// ```
    pub fn relative_increase(&self, samples: usize, parameters: usize) -> f64 {
        match self {
            Self::StandardErrors(z) => z * z / samples.saturating_sub(parameters).max(1) as f64,
            Self::RelativeIncrease(fraction) => *fraction,
        }
    }
}

/// The options of [snap_constants].
///
/// ```
/// # use minicas_stats::{SnapLimit, SnapOptions};
/// let options = SnapOptions::default();
/// assert_eq!(options.max_denominator, 12);
/// assert_eq!(options.limit, SnapLimit::StandardErrors(2.0));
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct SnapOptions {
    /// The constants that can get a new value. The default is each
    /// constant that [fittable_constants](crate::fittable_constants)
    /// returns. The scale of a parameter has no effect.
    pub parameters: Parameters,
    /// The largest denominator of a new value. The default is 12. With 1,
    /// each new value is an integer.
    pub max_denominator: u32,
    /// The increase of the loss that the function accepts. The default is
    /// 2 standard errors.
    pub limit: SnapLimit,
    /// The function also accepts a final loss that is larger than the
    /// initial loss by this value. The default is 0. An expression that
    /// fits the targets with no error has an initial loss of almost zero,
    /// and needs a value above zero here.
    pub max_increase: f64,
    /// The options of the fit of the other constants after each change.
    /// The function replaces [FitOptions::parameters].
    pub fit: FitOptions,
}

impl Default for SnapOptions {
    fn default() -> Self {
        Self {
            parameters: Parameters::Constants,
            max_denominator: 12,
            limit: SnapLimit::default(),
            max_increase: 0.0,
            fit: FitOptions::default(),
        }
    }
}

/// One constant with a new value. See [snap_constants].
#[derive(Debug, Clone, PartialEq)]
pub struct Snap {
    /// The identifier of the constant.
    pub id: NodeId,
    /// The value of the constant before the change.
    pub from: f64,
    /// The new value of the constant.
    pub to: TyValue,
    /// The predicted increase of the mean loss from the change. See
    /// [ConstantSignificance::predicted_increase].
    pub predicted_increase: f64,
    /// The mean loss after the change and the fit of the other constants.
    pub loss: f64,
}

/// The result of [snap_constants].
#[derive(Debug, Clone, PartialEq)]
pub struct SnapReport {
    /// The expression with the new constants. It has the structure of
    /// the first expression, so each identifier stays valid.
    pub expr: Node,
    /// The changes, in the order in which the function made them.
    pub snaps: Vec<Snap>,
    /// The mean squared-error loss of the first expression.
    pub initial_loss: f64,
    /// The mean squared-error loss of `expr`.
    pub final_loss: f64,
}

/// Returns the mean squared-error loss of the trace.
fn loss_of(trace: &BatchTrace<'_, f64>) -> Result<f64, FitError> {
    trace
        .mean_loss(Loss::SquaredError)
        .ok_or(FitError::NoResiduals)
}

/// Returns the candidate with the smallest predicted increase of the
/// loss: a constant, its new value and the predicted increase.
/// The new value is the fraction with a small denominator in the range
/// of values that increase the loss by at most `allowed`. `exact` gives
/// the exact value of a constant. A constant that has the fraction as
/// its exact value is not a candidate.
fn best_candidate(
    significance: &[ConstantSignificance],
    allowed: f64,
    max_denominator: u32,
    exact: impl Fn(NodeId) -> Option<TyValue>,
) -> Option<(ConstantSignificance, TyValue, f64)> {
    significance
        .iter()
        .filter(|item| item.curvature > 0.0)
        .filter_map(|item| {
            let range = (2.0 * allowed / item.curvature).sqrt();
            let to = simplest_fraction(item.estimate, range, max_denominator)?;
            let value = to.to_f64()?;
            // The float of a constant can be equal to the float of the
            // fraction when the exact values are different.
            (exact(item.id).as_ref() != Some(&to))
                .then(|| (*item, to, item.predicted_increase(value)))
        })
        .min_by(|a, b| a.2.total_cmp(&b.2))
}

/// Replaces fitted constants with simple numbers, while the loss stays
/// almost the same.
///
/// A fit gives a constant such as 1.0003 or 0.0001 where the data agree
/// with 1 or 0. With the simple number, the rules of `minicas-crs` can
/// remove the constant. The function does these steps until no constant
/// has a new value:
///
/// 1. Get the [constant_significance] of each constant that can change.
/// 2. For each constant, find the fraction with a small denominator among
///    the values for which the predicted loss is in the limit. Select the
///    constant with the smallest predicted increase of the loss.
/// 3. Give the constant the new value, and fit each other constant that
///    can change.
/// 4. Keep the change if the measured loss is in the limit. If not,
///    restore the constant. It gets no other value, and the next fits
///    can change it.
///
/// The limit is the initial loss plus the increases that [SnapOptions]
/// allows. The default limit depends on the number of samples. See
/// [SnapLimit]. A constant with a new value does not change again.
///
/// The function does not fit the constants first. Fit the constants
/// before the call, so the initial loss is the loss of the best constants.
///
/// # Errors
///
/// Returns [FitError::NoTargets] if the batch has no targets,
/// [FitError::NoResiduals] if the expression has no real value for any
/// sample, and the errors of the parameters that
/// [fit_constants](crate::fit_constants) lists.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, SnapOptions, snap_constants};
/// // The targets are 3x with a small error.
/// let n: Node = "2.99 * x + 0.02".parse().unwrap();
/// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0, 4.0])])
///     .unwrap()
///     .with_targets(vec![0.1, 2.9, 6.0, 9.1, 11.9])
///     .unwrap();
/// let report = snap_constants(&n, &batch, &SnapOptions::default()).unwrap();
/// assert_eq!(report.expr, "3 * x + 0".parse().unwrap());
/// // The default limit is 2 standard errors: for 5 samples and 2
/// // constants, 4 / (5 - 2) of the initial loss.
/// assert!(report.final_loss <= (1.0 + 4.0 / 3.0) * report.initial_loss);
/// ```
pub fn snap_constants(
    expr: &Node,
    batch: &Batch,
    options: &SnapOptions,
) -> Result<SnapReport, FitError> {
    if batch.targets().is_none() {
        return Err(FitError::NoTargets);
    }
    let first = BatchTrace::collect(expr, batch);
    let initial_loss = loss_of(&first)?;
    let index = first.program().index().clone();
    // The constants that can get a new value. The fit changes each of
    // them, and each constant that had no acceptable new value.
    let mut candidates: Vec<NodeId> = match &options.parameters {
        Parameters::Constants => fittable(first.program()),
        Parameters::Only(only) => only.iter().map(|p| p.id).collect(),
    };
    let mut rejected: Vec<NodeId> = Vec::new();
    let linear =
        |ids: &[NodeId]| Parameters::Only(ids.iter().copied().map(Parameter::linear).collect());
    // The check of the parameters, also if no constant gets a new value.
    constant_significance(&first, &linear(&candidates))?;
    let relative = options
        .limit
        .relative_increase(first.residual_count(), candidates.len());
    let limit = initial_loss * (1.0 + relative) + options.max_increase;
    let (mut current, mut loss) = (expr.clone(), initial_loss);
    let mut snaps = Vec::new();
    // Each step changes the expression and the lists of the constants, so
    // the search is a loop.
    while !candidates.is_empty() {
        let fitted: Vec<NodeId> = candidates.iter().chain(&rejected).copied().collect();
        let trace = BatchTrace::collect(&current, batch);
        let significance = constant_significance(&trace, &linear(&fitted))?;
        let allowed = (limit - loss).max(0.0);
        let exact = |id: NodeId| {
            let node = current.get(index.path(id)?.iter())?;
            node.as_const().map(|c| c.value().clone())
        };
        let Some((item, to, predicted_increase)) = best_candidate(
            &significance[..candidates.len()],
            allowed,
            options.max_denominator,
            exact,
        ) else {
            break;
        };
        candidates.retain(|id| *id != item.id);
        let others: Vec<NodeId> = candidates.iter().chain(&rejected).copied().collect();
        let mut candidate = current.clone();
        let path = index
            .path(item.id)
            .expect("the constant is a node of the expression");
        *candidate
            .get_mut(path.iter())
            .expect("the expression has the structure of the index") = Node::constant(to.clone());
        let measured = if others.is_empty() {
            loss_of(&BatchTrace::collect(&candidate, batch)).map(|loss| (candidate, loss))
        } else {
            let fit = FitOptions {
                parameters: linear(&others),
                ..options.fit.clone()
            };
            fit_constants(&BatchTrace::collect(&candidate, batch), &fit)
                .map(|report| (report.expr, report.final_loss))
        };
        // An error shows that the expression has no value with the new
        // constant, such as a division by zero for each sample. The
        // constant keeps its value, as it does if the loss is too large.
        match measured {
            Ok((fitted, measured)) if measured <= limit => {
                snaps.push(Snap {
                    id: item.id,
                    from: item.value,
                    to,
                    predicted_increase,
                    loss: measured,
                });
                (current, loss) = (fitted, measured);
            }
            _ => rejected.push(item.id),
        }
    }
    Ok(SnapReport {
        expr: current,
        snaps,
        initial_loss,
        final_loss: loss,
    })
}

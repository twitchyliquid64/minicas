//! The fit of the constants of an expression to the targets of a batch.
use crate::batch::Batch;
use crate::pass::{Op, Program};
use crate::stats::Loss;
use minicas_core::TyValue;
use minicas_core::ast::{BinaryOp, Node, NodeId};
use std::iter::once;

/// The method that [fit_constants] uses.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Method {
    /// Each iteration subtracts the gradient of the mean loss times `rate`
    /// from the constants. The fit stops if the loss increases.
    GradientDescent {
        /// The step size.
        rate: f64,
    },
    /// The Levenberg-Marquardt method. It needs no step size and
    /// converges in few iterations for a least squares problem.
    LevenbergMarquardt,
}

/// The constants that [fit_constants] can change.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Parameters {
    /// Each constant that [fittable_constants] returns.
    #[default]
    Constants,
    /// Only the constants with these identifiers.
    Only(Vec<NodeId>),
}

/// The settings of [fit_constants].
///
/// ```
/// # use minicas_stats::{FitOptions, Method};
/// let options = FitOptions {
///     method: Method::GradientDescent { rate: 0.1 },
///     max_iterations: 200,
///     ..FitOptions::default()
/// };
/// assert!(options.log_space.is_empty());
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct FitOptions {
    /// The method. The default is [Method::LevenbergMarquardt].
    pub method: Method,
    /// The constants that the fit can change.
    pub parameters: Parameters,
    /// The constants that the fit changes by a factor, not by an offset.
    /// The fit then uses the logarithm of the constant as the parameter,
    /// so the constant keeps its sign. A constant that is not positive
    /// changes by an offset. See
    /// [log_space_candidates](crate::log_space_candidates).
    pub log_space: Vec<NodeId>,
    /// The largest number of iterations. The default is 50.
    pub max_iterations: usize,
    /// The fit stops when an iteration decreases the loss by less than
    /// this fraction. The default is 1e-12.
    pub tolerance: f64,
}

impl Default for FitOptions {
    fn default() -> Self {
        Self {
            method: Method::LevenbergMarquardt,
            parameters: Parameters::Constants,
            log_space: Vec::new(),
            max_iterations: 50,
            tolerance: 1e-12,
        }
    }
}

/// The result of [fit_constants].
#[derive(Debug, Clone, PartialEq)]
pub struct FitReport {
    /// The expression with the fitted constants.
    pub expr: Node,
    /// The mean squared-error loss before the fit.
    pub initial_loss: f64,
    /// The mean squared-error loss of `expr`. It is not larger than
    /// `initial_loss`.
    pub final_loss: f64,
    /// The number of iterations that changed the constants.
    pub iterations: usize,
}

/// An error from [fit_constants].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FitError {
    /// The batch has no targets.
    #[error("the batch has no targets")]
    NoTargets,
    /// The expression has no constant that the fit can change.
    #[error("the expression has no constant to fit")]
    NoParameters,
    /// A parameter is not a rational constant of the expression.
    #[error("node {0} is not a rational constant")]
    NotAConstant(usize),
    /// The expression has no real value for any sample of the batch.
    #[error("the expression has no real value for any sample")]
    NoResiduals,
}

/// Returns the identifiers of the constants that [fit_constants] changes
/// by default: each rational constant, with two exceptions.
///
/// - The exponent of a power and the index of a root. They must stay
///   integers.
/// - A constant in a comparison. A comparison has no gradient. See
///   [tune_thresholds](crate::tune_thresholds).
///
/// ```
/// # use minicas_core::ast::{Node, NodeIndex};
/// # use minicas_stats::fittable_constants;
/// let n: Node = "{3 * pow(x, 2) if x < 4; otherwise 1}".parse().unwrap();
/// let index = NodeIndex::new(&n);
/// assert_eq!(
///     fittable_constants(&n),
///     vec![index.id_at([0, 0]).unwrap(), index.id_at([2]).unwrap()]
/// );
/// ```
pub fn fittable_constants(expr: &Node) -> Vec<NodeId> {
    let program = Program::new(expr);
    let index = program.index();
    let is_exponent = |id: NodeId| {
        index.parent(id).is_some_and(|parent| {
            matches!(
                program.op(parent),
                Op::Binary(BinaryOp::Pow | BinaryOp::Root)
            ) && index.children(parent).get(1) == Some(&id)
        })
    };
    let in_comparison = |id: NodeId| {
        std::iter::successors(index.parent(id), |id| index.parent(*id))
            .any(|ancestor| matches!(program.op(ancestor), Op::Binary(BinaryOp::Cmp(_))))
    };
    index
        .ids()
        .zip(expr.iter())
        .filter(|(_, n)| {
            n.as_const()
                .is_some_and(|c| matches!(c.value(), TyValue::Rational(_)))
        })
        .filter(|(id, _)| !is_exponent(*id) && !in_comparison(*id))
        .map(|(id, _)| id)
        .collect()
}

/// How the fit changes one constant.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Scale {
    /// The parameter is the constant.
    Linear,
    /// The parameter is the logarithm of the constant.
    Log,
}

/// One constant that the fit changes.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Parameter {
    id: NodeId,
    scale: Scale,
}

/// The sums of one evaluation of the batch.
#[derive(Debug, Clone, PartialEq)]
struct Evaluation {
    /// The number of samples with a residual.
    count: usize,
    /// The sum of the squares of the residuals.
    sum_of_squares: f64,
    /// The matrix `J^T J`, where the row of `J` for a sample holds the
    /// derivative of the root with respect to each parameter.
    jtj: Vec<Vec<f64>>,
    /// The vector `J^T r`, where `r` holds the residuals.
    jtr: Vec<f64>,
}

impl Evaluation {
    /// Returns the mean squared-error loss.
    fn loss(&self) -> f64 {
        Loss::SquaredError.value(1.0) * self.sum_of_squares / self.count as f64
    }
}

/// The expression and the state of the fit.
struct Model<'a> {
    program: Program,
    batch: &'a Batch,
    parameters: Vec<Parameter>,
}

impl Model<'_> {
    /// Returns the expression with the constants set to the values, or
    /// `None` if a value is not finite.
    fn with_constants(&self, expr: &Node, values: &[f64]) -> Option<Node> {
        self.parameters
            .iter()
            .zip(values)
            .try_fold(expr.clone(), |mut expr, (parameter, value)| {
                let path = self.program.index().path(parameter.id)?;
                // A value that is not finite ends the fit at the last
                // valid constants.
                *expr.get_mut(path.iter())? = Node::constant(TyValue::try_from(*value).ok()?);
                Some(expr)
            })
    }

    /// Evaluates the expression for each sample. `values` holds the
    /// current constants.
    fn evaluate(&self, expr: &Node, values: &[f64]) -> Evaluation {
        let k = self.parameters.len();
        let empty = Evaluation {
            count: 0,
            sum_of_squares: 0.0,
            jtj: vec![vec![0.0; k]; k],
            jtr: vec![0.0; k],
        };
        self.batch.samples().fold(empty, |mut sums, sample| {
            let pass = self.program.run(expr, &sample);
            let Some(r) = pass.residual else {
                return sums;
            };
            // The derivative of the root with respect to each parameter.
            // A constant in a part that the sample does not reach has no
            // effect. For a logarithmic parameter p with c = e^p, the
            // derivative with respect to p is c times the derivative with
            // respect to c.
            let row: Vec<f64> = self
                .parameters
                .iter()
                .zip(values)
                .map(|(parameter, value)| {
                    let s = pass.sensitivities[parameter.id.index()].unwrap_or(0.0);
                    match parameter.scale {
                        Scale::Linear => s,
                        Scale::Log => s * value,
                    }
                })
                .collect();
            sums.count += 1;
            sums.sum_of_squares += r * r;
            sums.jtj.iter_mut().zip(&row).for_each(|(sum_row, a)| {
                sum_row
                    .iter_mut()
                    .zip(&row)
                    .for_each(|(sum, b)| *sum += a * b);
            });
            sums.jtr
                .iter_mut()
                .zip(&row)
                .for_each(|(sum, a)| *sum += a * r);
            sums
        })
    }

    /// Returns the constants after a step of `delta` in the parameters.
    fn step(&self, values: &[f64], delta: &[f64]) -> Vec<f64> {
        self.parameters
            .iter()
            .zip(values.iter().zip(delta))
            .map(|(parameter, (value, d))| match parameter.scale {
                Scale::Linear => value + d,
                Scale::Log => value * d.exp(),
            })
            .collect()
    }
}

/// Solves a system of linear equations by Gaussian elimination with
/// partial pivoting. Each row holds the coefficients of one equation, then
/// its right-hand side. Returns `None` if the matrix is singular.
fn solve(mut rows: Vec<Vec<f64>>) -> Option<Vec<f64>> {
    if rows.is_empty() {
        return Some(Vec::new());
    }
    let magnitude = |row: &Vec<f64>| row.first().map_or(0.0, |x| x.abs());
    let pivot_at = rows
        .iter()
        .enumerate()
        .max_by(|a, b| magnitude(a.1).total_cmp(&magnitude(b.1)))
        .map(|(i, _)| i)?;
    let pivot = rows.swap_remove(pivot_at);
    let (head, tail) = pivot.split_first()?;
    if !head.is_finite() || head.abs() < f64::MIN_POSITIVE {
        return None;
    }
    // Remove the first unknown from each other equation.
    let reduced = rows
        .iter()
        .map(|row| {
            let (first, rest) = row.split_first()?;
            let factor = first / head;
            Some(
                rest.iter()
                    .zip(tail)
                    .map(|(x, p)| x - factor * p)
                    .collect::<Vec<f64>>(),
            )
        })
        .collect::<Option<Vec<_>>>()?;
    let solved = solve(reduced)?;
    let (rhs, coefficients) = tail.split_last()?;
    let known: f64 = coefficients.iter().zip(&solved).map(|(c, x)| c * x).sum();
    let x = (rhs - known) / head;
    x.is_finite().then(|| once(x).chain(solved).collect())
}

/// Returns the step of the parameters for the method. `damping` is the
/// damping factor of the Levenberg-Marquardt method.
fn step_for(method: Method, evaluation: &Evaluation, damping: f64) -> Option<Vec<f64>> {
    match method {
        // The gradient of the mean loss is `-J^T r / n`.
        Method::GradientDescent { rate } => Some(
            evaluation
                .jtr
                .iter()
                .map(|x| rate * x / evaluation.count as f64)
                .collect(),
        ),
        // Solve `(J^T J + damping * diag(J^T J)) delta = J^T r`.
        Method::LevenbergMarquardt => solve(
            evaluation
                .jtj
                .iter()
                .zip(&evaluation.jtr)
                .enumerate()
                .map(|(i, (row, rhs))| {
                    row.iter()
                        .enumerate()
                        .map(|(j, x)| match (i == j, *x) {
                            // A parameter with no effect on a sample has a
                            // row and a column of zeros. A diagonal of 1
                            // gives it a step of zero.
                            (true, 0.0) => 1.0,
                            (true, x) => x * (1.0 + damping),
                            (false, x) => x,
                        })
                        .chain(once(*rhs))
                        .collect()
                })
                .collect(),
        ),
    }
}

/// Changes the constants of the expression to decrease the mean squared
/// error between the expression and the targets of the batch.
///
/// The loss is the mean of half of the square of the residual, over the
/// samples for which the expression has a real value. The fit does not
/// accept constants that give a value to fewer samples.
///
/// The new constants are the exact rational values of floats.
///
/// # Errors
///
/// Returns [FitError::NoTargets] if the batch has no targets,
/// [FitError::NoParameters] if there is no constant to fit,
/// [FitError::NotAConstant] if a parameter in the options is not a
/// rational constant, and [FitError::NoResiduals] if the expression has no
/// real value for any sample.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, FitOptions, fit_constants};
/// let n: Node = "1 * x + 0".parse().unwrap();
/// let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0])])
///     .unwrap()
///     .with_targets(vec![1.0, 3.0, 5.0, 7.0])
///     .unwrap();
/// let report = fit_constants(&n, &batch, &FitOptions::default()).unwrap();
/// assert!(report.final_loss < 1e-20);
/// assert_eq!(report.expr, "2 * x + 1".parse().unwrap());
/// ```
pub fn fit_constants(
    expr: &Node,
    batch: &Batch,
    options: &FitOptions,
) -> Result<FitReport, FitError> {
    if batch.targets().is_none() {
        return Err(FitError::NoTargets);
    }
    let program = Program::new(expr);
    let ids = match &options.parameters {
        Parameters::Constants => fittable_constants(expr),
        Parameters::Only(ids) => ids.clone(),
    };
    let constants = ids
        .iter()
        .map(|id| {
            program
                .index()
                .node(expr, *id)
                .and_then(Node::as_const)
                .and_then(|c| c.value().to_f64())
                .ok_or(FitError::NotAConstant(id.index()))
        })
        .collect::<Result<Vec<f64>, _>>()?;
    if constants.is_empty() {
        return Err(FitError::NoParameters);
    }
    let model = Model {
        program,
        batch,
        parameters: ids
            .iter()
            .zip(&constants)
            .map(|(id, value)| Parameter {
                id: *id,
                scale: if options.log_space.contains(id) && *value > 0.0 {
                    Scale::Log
                } else {
                    Scale::Linear
                },
            })
            .collect(),
    };

    let initial = model.evaluate(expr, &constants);
    if initial.count == 0 {
        return Err(FitError::NoResiduals);
    }
    let initial_loss = initial.loss();

    // The state of the iteration. Each pass tries one step and keeps it
    // only if it decreases the loss.
    let mut current = (expr.clone(), constants, initial);
    let mut damping = 1e-3;
    let mut iterations = 0;
    for _ in 0..options.max_iterations {
        let (current_expr, values, evaluation) = &current;
        let candidate = step_for(options.method, evaluation, damping).and_then(|delta| {
            let values = model.step(values, &delta);
            let expr = model.with_constants(current_expr, &values)?;
            let evaluation = model.evaluate(&expr, &values);
            (evaluation.count == current.2.count && evaluation.loss().is_finite())
                .then_some((expr, values, evaluation))
        });
        let improved = candidate.filter(|(_, _, e)| e.loss() < evaluation.loss());
        match (improved, options.method) {
            (Some(next), _) => {
                let decrease = evaluation.loss() - next.2.loss();
                let done = decrease <= options.tolerance * evaluation.loss();
                current = next;
                damping = (damping * 0.3).max(1e-12);
                iterations += 1;
                if done {
                    break;
                }
            }
            // A larger damping factor gives a shorter step.
            (None, Method::LevenbergMarquardt) if damping < 1e12 => damping *= 10.0,
            (None, _) => break,
        }
    }

    let (expr, _, evaluation) = current;
    Ok(FitReport {
        expr,
        initial_loss,
        final_loss: evaluation.loss(),
        iterations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use minicas_core::ast::NodeIndex;

    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() <= 1e-6 * (1.0 + b.abs())
    }

    /// Returns the value of the constant at the path.
    fn constant_at(expr: &Node, path: &[usize]) -> f64 {
        expr.get(path.iter().copied())
            .and_then(Node::as_const)
            .and_then(|c| c.value().to_f64())
            .unwrap()
    }

    fn batch(xs: &[f64], f: impl Fn(f64) -> f64) -> Batch {
        Batch::new([("x", xs.to_vec())])
            .unwrap()
            .with_targets(xs.iter().map(|x| f(*x)).collect())
            .unwrap()
    }

    const XS: [f64; 8] = [-2.0, -1.0, -0.5, 0.5, 1.0, 1.5, 2.0, 3.0];

    #[test]
    fn solve_gives_the_solution_of_a_system() {
        // 2a + b = 5, a - b = 1, so a = 2 and b = 1.
        let x = solve(vec![vec![2.0, 1.0, 5.0], vec![1.0, -1.0, 1.0]]).unwrap();
        assert!(close(x[0], 2.0) && close(x[1], 1.0));
    }

    #[test]
    fn solve_uses_a_pivot_that_is_not_zero() {
        // b = 3, a + b = 4.
        let x = solve(vec![vec![0.0, 1.0, 3.0], vec![1.0, 1.0, 4.0]]).unwrap();
        assert!(close(x[0], 1.0) && close(x[1], 3.0));
    }

    #[test]
    fn solve_rejects_a_singular_matrix() {
        assert_eq!(solve(vec![vec![1.0, 2.0, 3.0], vec![2.0, 4.0, 6.0]]), None);
    }

    #[test]
    fn levenberg_marquardt_fits_a_linear_model_exactly() {
        let n: Node = "1 * x + 0".parse().unwrap();
        let report =
            fit_constants(&n, &batch(&XS, |x| -3.0 * x + 0.5), &FitOptions::default()).unwrap();
        assert!(report.final_loss < 1e-20);
        assert!(close(constant_at(&report.expr, &[0, 0]), -3.0));
        assert!(close(constant_at(&report.expr, &[1]), 0.5));
        assert!(report.initial_loss > 1.0);
    }

    #[test]
    fn levenberg_marquardt_fits_a_non_linear_model() {
        // The target is 4 / (x + 5).
        let n: Node = "1 / (x + 4)".parse().unwrap();
        let report =
            fit_constants(&n, &batch(&XS, |x| 4.0 / (x + 5.0)), &FitOptions::default()).unwrap();
        assert!(report.final_loss < 1e-12, "{}", report.final_loss);
        assert!(close(constant_at(&report.expr, &[0]), 4.0));
        assert!(close(constant_at(&report.expr, &[1, 1]), 5.0));
    }

    #[test]
    fn gradient_descent_decreases_the_loss() {
        let n: Node = "1 * x + 0".parse().unwrap();
        let options = FitOptions {
            method: Method::GradientDescent { rate: 0.1 },
            max_iterations: 300,
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 2.0 * x + 1.0), &options).unwrap();
        assert!(report.final_loss < 1e-6 * report.initial_loss);
        assert!(close(constant_at(&report.expr, &[0, 0]), 2.0));
        assert!(report.iterations > 1);
    }

    #[test]
    fn gradient_descent_with_a_rate_that_is_too_large_keeps_the_start() {
        let n: Node = "1 * x + 0".parse().unwrap();
        let options = FitOptions {
            method: Method::GradientDescent { rate: 100.0 },
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 2.0 * x + 1.0), &options).unwrap();
        assert_eq!(report.expr, n);
        assert_eq!(report.iterations, 0);
        assert_eq!(report.final_loss, report.initial_loss);
    }

    #[test]
    fn exponents_are_not_parameters() {
        let n: Node = "1 * pow(x, 2)".parse().unwrap();
        let report =
            fit_constants(&n, &batch(&XS, |x| 5.0 * x * x), &FitOptions::default()).unwrap();
        assert_eq!(report.expr, "5 * pow(x, 2)".parse().unwrap());
    }

    #[test]
    fn only_the_given_parameters_change() {
        let n: Node = "1 * x + 0".parse().unwrap();
        let index = NodeIndex::new(&n);
        let options = FitOptions {
            parameters: Parameters::Only(vec![index.id_at([1]).unwrap()]),
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| x + 7.0), &options).unwrap();
        assert_eq!(report.expr, "1 * x + 7".parse().unwrap());
    }

    #[test]
    fn log_space_parameter_keeps_its_sign() {
        // The best constant for a linear parameter is negative. A
        // logarithmic parameter stays positive.
        let n: Node = "2 * x".parse().unwrap();
        let index = NodeIndex::new(&n);
        let options = FitOptions {
            log_space: vec![index.id_at([0]).unwrap()],
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| -x), &options).unwrap();
        assert!(constant_at(&report.expr, &[0]) > 0.0);
        assert!(report.final_loss < report.initial_loss);
    }

    #[test]
    fn log_space_parameter_fits_a_scale() {
        let n: Node = "2 * x".parse().unwrap();
        let index = NodeIndex::new(&n);
        let options = FitOptions {
            log_space: vec![index.id_at([0]).unwrap()],
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 1000.0 * x), &options).unwrap();
        assert!(close(constant_at(&report.expr, &[0]), 1000.0));
    }

    #[test]
    fn constant_in_a_branch_uses_only_the_samples_of_the_branch() {
        let n: Node = "{0 if x < 0; otherwise 0 * x}".parse().unwrap();
        let target = |x: f64| if x < 0.0 { -4.0 } else { 3.0 * x };
        let report = fit_constants(&n, &batch(&XS, target), &FitOptions::default()).unwrap();
        assert!(close(constant_at(&report.expr, &[0]), -4.0));
        assert!(close(constant_at(&report.expr, &[2, 0]), 3.0));
    }

    #[test]
    fn parameter_with_no_gradient_does_not_stop_the_fit() {
        // The constant in the condition has no gradient.
        let n: Node = "{1 * x if x < 100; otherwise 0}".parse().unwrap();
        let index = NodeIndex::new(&n);
        let options = FitOptions {
            parameters: Parameters::Only(vec![
                index.id_at([0, 0]).unwrap(),
                index.id_at([1, 1]).unwrap(),
            ]),
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 6.0 * x), &options).unwrap();
        assert!(close(constant_at(&report.expr, &[0, 0]), 6.0));
        assert_eq!(constant_at(&report.expr, &[1, 1]), 100.0);
    }

    #[test]
    fn fit_reports_its_failure_cases() {
        let n: Node = "1 * x".parse().unwrap();
        let no_targets = Batch::new([("x", vec![1.0])]).unwrap();
        assert_eq!(
            fit_constants(&n, &no_targets, &FitOptions::default()),
            Err(FitError::NoTargets)
        );

        let with_targets = batch(&XS, |x| x);
        let no_constants: Node = "x + x".parse().unwrap();
        assert_eq!(
            fit_constants(&no_constants, &with_targets, &FitOptions::default()),
            Err(FitError::NoParameters)
        );

        let index = NodeIndex::new(&n);
        let x = index.id_at([1]).unwrap();
        let options = FitOptions {
            parameters: Parameters::Only(vec![x]),
            ..FitOptions::default()
        };
        assert_eq!(
            fit_constants(&n, &with_targets, &options),
            Err(FitError::NotAConstant(x.index()))
        );

        let unknown: Node = "1 * z".parse().unwrap();
        assert_eq!(
            fit_constants(&unknown, &with_targets, &FitOptions::default()),
            Err(FitError::NoResiduals)
        );
    }

    #[test]
    fn fit_does_not_accept_constants_that_lose_samples() {
        // A step to a constant of zero gives a division by zero.
        let n: Node = "x / 1".parse().unwrap();
        let report = fit_constants(&n, &batch(&XS, |x| x / 2.0), &FitOptions::default()).unwrap();
        assert!(close(constant_at(&report.expr, &[1]), 2.0));
    }
}

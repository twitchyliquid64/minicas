//! The fit of the constants of an expression to the targets of a batch.
use crate::batch::Batch;
use crate::eval::Evaluator;
use crate::float::Float;
use crate::program::{Op, Program};
use crate::redundancy::{RedundantDirection, minimum_norm_step, null_directions};
use crate::stats::Loss;
use crate::trace::BatchTrace;
use minicas_core::TyValue;
use minicas_core::ast::{BinaryOp, Node, NodeId, UnaryOp};
use std::borrow::Cow;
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

/// How [fit_constants] changes one constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Scale {
    /// The fit changes the constant by an offset.
    #[default]
    Linear,
    /// The fit changes the constant by a factor. It uses the logarithm of
    /// the constant as the parameter, so the constant stays positive. The
    /// constant must be positive. See
    /// [log_space_candidates](crate::log_space_candidates).
    Log,
}

/// One constant that [fit_constants] changes.
///
/// ```
/// # use minicas_core::ast::{Node, NodeIndex};
/// # use minicas_stats::{Parameter, Scale};
/// let n: Node = "3 * x".parse().unwrap();
/// let three = NodeIndex::new(&n).id_at([0]).unwrap();
/// assert_eq!(Parameter::log(three), Parameter { id: three, scale: Scale::Log });
/// assert_eq!(Parameter::linear(three).scale, Scale::Linear);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Parameter {
    /// The identifier of the constant.
    pub id: NodeId,
    /// How the fit changes the constant.
    pub scale: Scale,
}

impl Parameter {
    /// Returns a parameter that the fit changes by an offset.
    pub fn linear(id: NodeId) -> Self {
        Self {
            id,
            scale: Scale::Linear,
        }
    }

    /// Returns a parameter that the fit changes by a factor.
    pub fn log(id: NodeId) -> Self {
        Self {
            id,
            scale: Scale::Log,
        }
    }
}

/// The constants that [fit_constants] can change.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Parameters {
    /// Each constant that [fittable_constants] returns, with
    /// [Scale::Linear].
    #[default]
    Constants,
    /// Only these constants.
    Only(Vec<Parameter>),
}

impl Parameters {
    /// Returns each constant that [fittable_constants] returns for the
    /// expression. A constant with an identifier in `log` has
    /// [Scale::Log]. Each other constant has [Scale::Linear]. An
    /// identifier in `log` that is not a fittable constant is not a
    /// parameter.
    ///
    /// ```
    /// # use minicas_core::ast::{Node, NodeIndex};
    /// # use minicas_stats::{Parameter, Parameters};
    /// let n: Node = "3 * x + 1".parse().unwrap();
    /// let index = NodeIndex::new(&n);
    /// let (three, one) = (index.id_at([0, 0]).unwrap(), index.id_at([1]).unwrap());
    /// assert_eq!(
    ///     Parameters::with_log_scale(&n, &[three]),
    ///     Parameters::Only(vec![Parameter::log(three), Parameter::linear(one)])
    /// );
    /// ```
    pub fn with_log_scale(expr: &Node, log: &[NodeId]) -> Self {
        Self::Only(
            fittable_constants(expr)
                .into_iter()
                .map(|id| {
                    if log.contains(&id) {
                        Parameter::log(id)
                    } else {
                        Parameter::linear(id)
                    }
                })
                .collect(),
        )
    }
}

/// The float type that [fit_constants] evaluates the expression with.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Precision {
    /// `f64`. It gives the smallest rounding error.
    #[default]
    Double,
    /// `f32`. The fit stops at a larger loss, because a step that is
    /// smaller than the rounding error does not change the loss.
    Single,
}

impl Precision {
    /// Returns the relative rounding error of one operation with the float
    /// type.
    fn epsilon(self) -> f64 {
        match self {
            Self::Double => f64::EPSILON,
            Self::Single => f64::from(f32::EPSILON),
        }
    }
}

/// What [fit_constants] does if more than one set of constants gives the
/// same values. See [redundant_directions](crate::redundant_directions).
///
/// An expression such as `a[Yes: 1, No: 2] + 10` has many sets of
/// constants with the same values: an increase of each entry and the same
/// decrease of the constant change no value.
///
/// ```
/// # use minicas_core::{EnumTy, ast::Node};
/// # use minicas_stats::{Batch, FitOptions, Gauge, Program, fit_constants};
/// let answer = EnumTy::new(["Yes", "No"]).unwrap();
/// let batch = Batch::new([("x", vec![0.0, 0.0])])
///     .unwrap()
///     .with_categories("a", answer.clone(), answer.variants())
///     .unwrap()
///     .with_targets(vec![11.0, 12.0])
///     .unwrap();
/// let options = FitOptions { gauge: Gauge::MinimumNorm, ..FitOptions::default() };
///
/// // Each start gives the entries -0.5 and 0.5, with a mean of zero, and
/// // the constant 11.5.
/// for start in ["a[Yes: 0, No: 0] + 0", "a[Yes: 7, No: 5] + 3"] {
///     let start: Node = start.parse().unwrap();
///     let report = fit_constants(&start, &batch, &options).unwrap();
///     let constants: Vec<f64> = Program::new(&report.expr).constants(&report.expr).unwrap();
///     let expected = [-0.5, 0.5, 11.5];
///     assert!(constants.iter().zip(expected).all(|(c, e)| (c - e).abs() < 1e-9));
///     assert_eq!(report.redundant.len(), 1);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Gauge {
    /// The fit returns the set of constants that its steps reach. The
    /// starting constants select the set. The fit does not look for
    /// redundant directions.
    #[default]
    Free,
    /// After the fit, move the constants along the redundant directions to
    /// one set that does not depend on the starting constants. The move
    /// does not increase the loss, except for the rounding error.
    ///
    /// The set has the smallest sum of the squares of the entries of
    /// embeddings. For an embedding plus a constant, the entries then have
    /// a mean of zero. A redundant direction with no entry of an embedding
    /// gets the smallest sum of the squares of its parameters. A parameter
    /// with [Scale::Log] counts as its logarithm.
    ///
    /// The cost of the search for the directions grows with the cube of
    /// the number of parameters.
    MinimumNorm,
}

/// The settings of [fit_constants].
///
/// ```
/// # use minicas_stats::{FitOptions, Method, Precision};
/// let options = FitOptions {
///     method: Method::GradientDescent { rate: 0.1 },
///     max_iterations: 200,
///     ..FitOptions::default()
/// };
/// assert_eq!(options.precision, Precision::Double);
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct FitOptions {
    /// The method. The default is [Method::LevenbergMarquardt].
    pub method: Method,
    /// The constants that the fit can change.
    pub parameters: Parameters,
    /// The float type of the evaluation. The default is
    /// [Precision::Double].
    pub precision: Precision,
    /// The largest number of iterations. The default is 50.
    pub max_iterations: usize,
    /// The fit stops when an iteration decreases the loss by less than
    /// this fraction. The default is 1e-12.
    pub tolerance: f64,
    /// What the fit does if more than one set of constants gives the same
    /// values. The default is [Gauge::Free].
    pub gauge: Gauge,
}

impl Default for FitOptions {
    fn default() -> Self {
        Self {
            method: Method::LevenbergMarquardt,
            parameters: Parameters::Constants,
            precision: Precision::Double,
            max_iterations: 50,
            tolerance: 1e-12,
            gauge: Gauge::Free,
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
    /// `initial_loss`, except for the rounding error of a move with
    /// [Gauge::MinimumNorm].
    pub final_loss: f64,
    /// The number of iterations that changed the constants.
    pub iterations: usize,
    /// The parameters that have no effect on the value of `expr` for any
    /// sample of the batch, in the order of the parameters. The batch does
    /// not identify them, and the fit does not change them. An example is
    /// the entry of an embedding for a variant that no sample has.
    pub unidentified: Vec<NodeId>,
    /// The redundant directions of the parameters of `expr`, if the fit
    /// has [Gauge::MinimumNorm]. Empty with [Gauge::Free], which does not
    /// look for them.
    pub redundant: Vec<RedundantDirection>,
}

/// An error from [fit_constants].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum FitError {
    /// The batch has no targets.
    #[error("the batch has no targets")]
    NoTargets,
    /// The expression has no constant that the fit can change.
    #[error("the expression has no constant to fit")]
    NoParameters,
    /// A parameter is not a rational constant of the expression.
    #[error("node {} is not a rational constant", .0.index())]
    NotAConstant(NodeId),
    /// A parameter with [Scale::Log] is a constant that is not positive.
    #[error("the constant at node {} is not positive, so it has no logarithm", .0.index())]
    NotPositive(NodeId),
    /// Two parameters are the same constant.
    #[error("the constant at node {} is a parameter two times", .0.index())]
    DuplicateParameter(NodeId),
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
    fittable(&Program::new(expr))
}

/// Returns the fittable constants of the expression of the program. See
/// [fittable_constants].
pub(crate) fn fittable(program: &Program) -> Vec<NodeId> {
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
    program
        .constant_ids()
        .iter()
        .copied()
        .filter(|id| !is_exponent(*id) && !in_comparison(*id))
        .collect()
}

/// One constant that the fit changes.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Slot {
    pub(crate) id: NodeId,
    /// The position of the constant in the constants of the program.
    position: usize,
    scale: Scale,
}

/// The sums of one evaluation of the batch.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Evaluation {
    /// The number of samples for which the expression has a real value.
    pub(crate) count: usize,
    /// The sum of the squares of the residuals.
    sum_of_squares: f64,
    /// The matrix `J^T J`, where the row of `J` for a sample holds the
    /// derivative of the root with respect to each parameter.
    pub(crate) jtj: Vec<Vec<f64>>,
    /// The vector `J^T r`, where `r` holds the residuals.
    jtr: Vec<f64>,
    /// The sum of the squares of the targets. It gives the size of the
    /// rounding error of the loss.
    sum_of_squared_targets: f64,
}

impl Evaluation {
    /// Returns the sums of no samples for `k` parameters.
    fn empty(k: usize) -> Self {
        Self {
            count: 0,
            sum_of_squares: 0.0,
            jtj: vec![vec![0.0; k]; k],
            jtr: vec![0.0; k],
            sum_of_squared_targets: 0.0,
        }
    }

    /// Adds one sample for which the expression has a real value. `root`
    /// is the value of the root and `r` is the residual. `row` is the row
    /// of `J`: the position of each parameter that has an effect on the
    /// sample, and the derivative of the root with respect to it.
    fn add(&mut self, root: f64, r: f64, row: &[(usize, f64)]) {
        self.count += 1;
        self.sum_of_squares += r * r;
        // The target is the value of the root plus the residual.
        self.sum_of_squared_targets += (root + r) * (root + r);
        row.iter().for_each(|(i, a)| {
            row.iter().for_each(|(j, b)| self.jtj[*i][*j] += a * b);
            self.jtr[*i] += a * r;
        });
    }

    /// Returns the mean squared-error loss.
    fn loss(&self) -> f64 {
        Loss::SquaredError.value(1.0) * self.sum_of_squares / self.count as f64
    }
}

/// The evaluator of the expression and the parameters of the fit.
pub(crate) struct Model<'a, F> {
    evaluator: Evaluator<'a, F>,
    pub(crate) slots: Vec<Slot>,
    /// For each node of the program, the position of its parameter in
    /// `slots`, or `None` if the node is not a parameter.
    slot_of_node: Vec<Option<usize>>,
    /// For each parameter, true if it is an entry of an embedding or the
    /// operand of the negation that is an entry.
    is_entry: Vec<bool>,
}

impl<'a, F: Float> Model<'a, F> {
    /// Returns the model of the program for the batch and the parameters.
    /// `constants` holds the value of each constant of the program.
    ///
    /// # Errors
    ///
    /// Returns [FitError::NoParameters] if there is no parameter, and the
    /// errors of a parameter that [fit_constants] lists.
    fn new(
        program: &'a Program,
        batch: &Batch,
        constants: &[f64],
        parameters: &Parameters,
    ) -> Result<Self, FitError> {
        let slots = slots(program, constants, parameters)?;
        let slot_of_node = slots.iter().enumerate().fold(
            vec![None; program.index().node_count()],
            |mut slot_of_node, (position, slot)| {
                slot_of_node[slot.id.index()] = Some(position);
                slot_of_node
            },
        );
        // A negative number in the text of an expression is the negation
        // of a constant. That constant is the entry, with the other sign.
        let is_entry = slots
            .iter()
            .map(|slot| {
                std::iter::successors(program.index().parent(slot.id), |id| {
                    program.index().parent(*id)
                })
                .find(|ancestor| !matches!(program.op(*ancestor), Op::Unary(UnaryOp::Negate)))
                .is_some_and(|ancestor| matches!(program.op(ancestor), Op::Embed(_)))
            })
            .collect();
        Ok(Self {
            evaluator: program.evaluator::<F>(batch),
            slots,
            slot_of_node,
            is_entry,
        })
    }

    /// Evaluates the expression for each sample for which it has a real
    /// value. `constants` holds the value of each constant of the program.
    /// The residual of a sample is zero if the batch has no targets. The
    /// sums are `f64` for each float type, so the rounding error of a sum
    /// does not grow with the number of samples.
    fn evaluate(&mut self, constants: &[f64]) -> Evaluation {
        let Self {
            evaluator,
            slots,
            slot_of_node,
            ..
        } = self;
        let k = slots.len();
        let empty = Evaluation::empty(k);
        let floats: Vec<F> = constants.iter().map(|c| F::from_f64(*c)).collect();
        // The buffer for the row of `J` for one sample: the position of
        // each parameter that has an effect on the sample, and the
        // derivative of the root with respect to it. A sample reaches few
        // of the entries of an embedding, so the row has few items.
        let mut row: Vec<(usize, f64)> = Vec::with_capacity(k);
        (0..evaluator.sample_count()).fold(empty, |mut sums, sample| {
            let Some(forward) = evaluator.forward(sample, &floats) else {
                return sums;
            };
            let Some(root) = forward.root().real().map(F::to_f64) else {
                return sums;
            };
            let r = forward.residual().map_or(0.0, F::to_f64);
            let backward = forward.backward();
            // A constant in a part that the sample does not reach has no
            // effect, so only the reached nodes can add to the row. For a
            // logarithmic parameter p with c = e^p, the derivative with
            // respect to p is c times the derivative with respect to c.
            row.clear();
            row.extend(backward.reached().filter_map(|id| {
                let position = slot_of_node[id.index()]?;
                let s = backward.sensitivity(id).map(F::to_f64)?;
                let slot = &slots[position];
                let derivative = match slot.scale {
                    Scale::Linear => s,
                    Scale::Log => s * constants[slot.position],
                };
                (derivative != 0.0).then_some((position, derivative))
            }));
            sums.add(root, r, &row);
            sums
        })
    }

    /// Returns the value of each parameter: the constant, or its logarithm
    /// for a parameter with [Scale::Log].
    fn parameters(&self, constants: &[f64]) -> Vec<f64> {
        self.slots
            .iter()
            .map(|slot| match slot.scale {
                Scale::Linear => constants[slot.position],
                Scale::Log => constants[slot.position].ln(),
            })
            .collect()
    }

    /// Returns the two sizes that [Gauge::MinimumNorm] makes small: the sum
    /// of the squares of the parameters that are entries of embeddings,
    /// and the sum of the squares of all parameters.
    fn sizes(&self, constants: &[f64]) -> (f64, f64) {
        self.parameters(constants).iter().zip(&self.is_entry).fold(
            (0.0, 0.0),
            |(entries, all), (p, is_entry)| {
                let square = p * p;
                (entries + if *is_entry { square } else { 0.0 }, all + square)
            },
        )
    }

    /// Returns the constants after a step of `delta` in the parameters,
    /// or `None` if a constant is not finite after the step.
    fn step(&self, constants: &[f64], delta: &[f64]) -> Option<Vec<f64>> {
        let next = self
            .slots
            .iter()
            .zip(delta)
            .fold(constants.to_vec(), |mut next, (slot, d)| {
                let value = &mut next[slot.position];
                *value = match slot.scale {
                    Scale::Linear => *value + d,
                    Scale::Log => *value * d.exp(),
                };
                next
            });
        next.iter().all(|c| c.is_finite()).then_some(next)
    }

    /// Returns the expression with each parameter set to its value in
    /// `constants`. The other constants keep their exact values.
    fn write(&self, program: &Program, expr: &Node, constants: &[f64]) -> Node {
        self.slots.iter().fold(expr.clone(), |mut expr, slot| {
            let path = program
                .index()
                .path(slot.id)
                .expect("the index has each constant of the program");
            let value = TyValue::try_from(constants[slot.position])
                .expect("the fit keeps only finite constants");
            *expr
                .get_mut(path.iter())
                .expect("the program is the program of the expression") = Node::constant(value);
            expr
        })
    }
}

/// Solves a system of linear equations by Gaussian elimination with
/// partial pivoting. Each row holds the coefficients of one equation, then
/// its right-hand side. Returns `None` if the matrix is singular.
pub(crate) fn solve(mut rows: Vec<Vec<f64>>) -> Option<Vec<f64>> {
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

/// Returns the position and the scale of each parameter of the options.
/// `constants` holds the value of each constant of the program.
///
/// # Errors
///
/// Returns [FitError::NoParameters] if there is no parameter, and the
/// errors of a parameter that [fit_constants] lists.
pub(crate) fn slots(
    program: &Program,
    constants: &[f64],
    parameters: &Parameters,
) -> Result<Vec<Slot>, FitError> {
    let parameters: Cow<'_, [Parameter]> = match parameters {
        Parameters::Constants => fittable(program)
            .into_iter()
            .map(Parameter::linear)
            .collect(),
        Parameters::Only(parameters) => Cow::Borrowed(parameters),
    };
    if parameters.is_empty() {
        return Err(FitError::NoParameters);
    }
    parameters
        .iter()
        .enumerate()
        .map(|(i, parameter)| {
            // The identifiers of the constants are in pre-order, so they
            // are sorted. The error of the search is the position for an
            // insertion, which has no use here.
            let position = program
                .constant_ids()
                .binary_search(&parameter.id)
                .map_err(|_| FitError::NotAConstant(parameter.id))?;
            if parameters.iter().take(i).any(|p| p.id == parameter.id) {
                return Err(FitError::DuplicateParameter(parameter.id));
            }
            if parameter.scale == Scale::Log && constants[position] <= 0.0 {
                return Err(FitError::NotPositive(parameter.id));
            }
            Ok(Slot {
                id: parameter.id,
                position,
                scale: parameter.scale,
            })
        })
        .collect()
}

/// Returns the sums of the trace for the parameters in `slots`, which
/// [slots] returns for the program of the trace. The sums are equal to
/// the sums of [Model::evaluate] with `f64` floats and the constants of
/// the expression of the trace.
pub(crate) fn evaluation_of(trace: &BatchTrace<'_>, slots: &[Slot]) -> Evaluation {
    let constants = trace.constants();
    // For each constant of the program, the position of its parameter in
    // `slots`, or `None` if the constant is not a parameter.
    let slot_of_constant = slots.iter().enumerate().fold(
        vec![None; constants.len()],
        |mut slot_of_constant, (position, slot)| {
            slot_of_constant[slot.position] = Some(position);
            slot_of_constant
        },
    );
    // The buffer for the row of `J` for one sample.
    let mut row: Vec<(usize, f64)> = Vec::with_capacity(slots.len());
    trace
        .rows()
        .fold(Evaluation::empty(slots.len()), |mut sums, sample| {
            let Some(root) = sample.root else {
                return sums;
            };
            // For a logarithmic parameter p with c = e^p, the derivative
            // with respect to p is c times the derivative with respect to
            // c.
            row.clear();
            row.extend(sample.derivatives.iter().filter_map(|(constant, s)| {
                let position = slot_of_constant[*constant]?;
                let derivative = match slots[position].scale {
                    Scale::Linear => *s,
                    Scale::Log => s * constants[*constant],
                };
                (derivative != 0.0).then_some((position, derivative))
            }));
            sums.add(root, sample.residual.unwrap_or(0.0), &row);
            sums
        })
}

/// Changes the constants of the expression to decrease the mean squared
/// error between the expression and the targets of the batch.
///
/// The loss is the mean of half of the square of the residual, over the
/// samples for which the expression has a real value. The fit does not
/// accept constants that give a value to fewer samples.
///
/// The fit evaluates the expression with floats of the type that
/// [FitOptions::precision] selects, not with exact arithmetic. It builds
/// one [Program] and evaluates it with different constants in each
/// iteration. The new constants are the exact rational values of floats.
/// A constant that is not a parameter keeps its exact value.
///
/// The entries of an embedding are constants, so the fit learns one value
/// for each variant from the samples that have the variant. The cost of a
/// sample does not depend on the number of entries. An entry for a variant
/// that no sample has stays unchanged, and it is in
/// [FitReport::unidentified]. See [Batch::with_categories] for an example.
///
/// # Errors
///
/// Returns [FitError::NoTargets] if the batch has no targets,
/// [FitError::NoParameters] if there is no constant to fit,
/// [FitError::NotAConstant] if a parameter in the options is not a
/// rational constant, [FitError::DuplicateParameter] if two parameters are
/// the same constant, [FitError::NotPositive] if a parameter with
/// [Scale::Log] is not positive, and [FitError::NoResiduals] if the
/// expression has no real value for any sample.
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
    match options.precision {
        Precision::Double => fit::<f64>(expr, batch, options),
        Precision::Single => fit::<f32>(expr, batch, options),
    }
}

/// Fits the constants with floats of the type `F`. See [fit_constants].
fn fit<F: Float>(expr: &Node, batch: &Batch, options: &FitOptions) -> Result<FitReport, FitError> {
    if batch.targets().is_none() {
        return Err(FitError::NoTargets);
    }
    let program = Program::new(expr);
    let constants: Vec<f64> = program
        .constants(expr)
        .expect("the program is the program of the expression");
    let mut model = Model::<F>::new(&program, batch, &constants, &options.parameters)?;

    let initial = model.evaluate(&constants);
    if initial.count == 0 {
        return Err(FitError::NoResiduals);
    }
    let initial_loss = initial.loss();

    let (mut current, mut iterations) = descend(&mut model, options, (constants, initial));
    let (moves, redundant) = match options.gauge {
        Gauge::Free => (0, Vec::new()),
        Gauge::MinimumNorm => {
            let (next, moved) = select_minimum_norm(&mut model, options, current);
            current = next;
            let directions = null_directions(&current.1.jtj, redundancy_tolerance(options));
            let ids = || model.slots.iter().map(|slot| slot.id);
            (moved, directions.iter().map(|d| d.report(ids())).collect())
        }
    };
    iterations += moves;

    let (constants, evaluation) = current;
    // A parameter with no effect on any sample has a diagonal of zero in
    // `J^T J`.
    let unidentified = model
        .slots
        .iter()
        .zip(&evaluation.jtj)
        .enumerate()
        .filter(|(position, (_, row))| row[*position] == 0.0)
        .map(|(_, (slot, _))| slot.id)
        .collect();
    Ok(FitReport {
        // With no kept step, each constant keeps its exact value.
        expr: if iterations == 0 {
            expr.clone()
        } else {
            model.write(&program, expr, &constants)
        },
        initial_loss,
        final_loss: evaluation.loss(),
        iterations,
        unidentified,
        redundant,
    })
}

/// The constants of a model and their evaluation.
type State = (Vec<f64>, Evaluation);

/// The largest number of moves along the redundant directions in one fit.
/// A direction that is redundant only to first order needs more than one
/// move.
const GAUGE_ROUNDS: usize = 8;

/// The largest number of times that a move along the redundant directions
/// is made shorter before the fit stops.
const GAUGE_HALVINGS: i32 = 4;

/// Returns the largest curvature of a redundant direction for the fit. An
/// evaluation with `f32` floats has a larger rounding error in `J^T J`.
fn redundancy_tolerance(options: &FitOptions) -> f64 {
    match options.precision {
        Precision::Double => 1e-9,
        Precision::Single => 1e-5,
    }
}

/// Moves the constants along the redundant directions of the parameters
/// to the set that [Gauge::MinimumNorm] describes. Returns the new state
/// and the number of steps that changed the constants.
///
/// A move changes the loss if a direction is redundant only to first
/// order. So each move is followed by steps of the fit, and the function
/// keeps the result only if the loss does not increase by more than the
/// rounding error.
fn select_minimum_norm<F: Float>(
    model: &mut Model<'_, F>,
    options: &FitOptions,
    start: State,
) -> (State, usize) {
    let mut current = start;
    let mut changes = 0;
    for _ in 0..GAUGE_ROUNDS {
        let (constants, evaluation) = &current;
        let directions = null_directions(&evaluation.jtj, redundancy_tolerance(options));
        let parameters = model.parameters(constants);
        let delta = minimum_norm_step(&directions, &parameters, &model.is_entry);
        let length = |xs: &[f64]| xs.iter().map(|x| x * x).sum::<f64>().sqrt();
        if length(&delta) <= 1e-10 * (1.0 + length(&parameters)) {
            break;
        }
        // The rounding error of the mean loss: each residual has an error
        // of some units in the last place of its target.
        let rounding = (16.0 * options.precision.epsilon()).powi(2)
            * evaluation.sum_of_squared_targets
            / evaluation.count as f64;
        let limit = evaluation.loss() * (1.0 + 1e-9) + rounding;
        let size = model.sizes(constants);
        let accepted = (0..=GAUGE_HALVINGS).find_map(|halvings| {
            let fraction = 0.5f64.powi(halvings);
            let shorter: Vec<f64> = delta.iter().map(|d| d * fraction).collect();
            let moved = model.step(constants, &shorter)?;
            let next = model.evaluate(&moved);
            if next.count != evaluation.count || !next.loss().is_finite() {
                return None;
            }
            let (polished, steps) = descend(model, options, (moved, next));
            // A move along a direction that is redundant only to first
            // order can be too long. Then the steps of the fit give a set
            // of constants that is not smaller, and a shorter move is
            // necessary.
            (polished.1.loss() <= limit && smaller(model.sizes(&polished.0), size))
                .then_some((polished, steps + 1))
        });
        match accepted {
            Some((next, steps)) => {
                current = next;
                changes += steps;
            }
            None => break,
        }
    }
    (current, changes)
}

/// Returns true if the first pair of sizes is smaller than the second
/// pair. See [Model::sizes]. The size of the entries decides. If the two
/// are equal within the rounding error, the size of all parameters
/// decides.
fn smaller(a: (f64, f64), b: (f64, f64)) -> bool {
    let margin = |x: f64| 1e-12 * (1.0 + x);
    a.0 < b.0 - margin(b.0) || (a.0 <= b.0 + margin(b.0) && a.1 < b.1 - margin(b.1))
}

/// Runs the iterations of the method from the start. Each pass tries one
/// step and keeps it only if it decreases the loss. Returns the last state
/// and the number of iterations that changed the constants.
fn descend<F: Float>(
    model: &mut Model<'_, F>,
    options: &FitOptions,
    start: State,
) -> (State, usize) {
    let mut current = start;
    let mut damping = 1e-3;
    let mut iterations = 0;
    for _ in 0..options.max_iterations {
        let (constants, evaluation) = &current;
        let candidate = step_for(options.method, evaluation, damping)
            .and_then(|delta| model.step(constants, &delta))
            .and_then(|constants| {
                let next = model.evaluate(&constants);
                (next.count == evaluation.count && next.loss().is_finite())
                    .then_some((constants, next))
            });
        let improved = candidate.filter(|(_, next)| next.loss() < evaluation.loss());
        match (improved, options.method) {
            (Some(next), _) => {
                let decrease = evaluation.loss() - next.1.loss();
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
    (current, iterations)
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
            parameters: Parameters::Only(vec![Parameter::linear(index.id_at([1]).unwrap())]),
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
            parameters: Parameters::Only(vec![Parameter::log(index.id_at([0]).unwrap())]),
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
            parameters: Parameters::Only(vec![Parameter::log(index.id_at([0]).unwrap())]),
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
                Parameter::linear(index.id_at([0, 0]).unwrap()),
                Parameter::linear(index.id_at([1, 1]).unwrap()),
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
            parameters: Parameters::Only(vec![Parameter::linear(x)]),
            ..FitOptions::default()
        };
        assert_eq!(
            fit_constants(&n, &with_targets, &options),
            Err(FitError::NotAConstant(x))
        );

        let one = index.id_at([0]).unwrap();
        let twice = FitOptions {
            parameters: Parameters::Only(vec![Parameter::linear(one), Parameter::log(one)]),
            ..FitOptions::default()
        };
        assert_eq!(
            fit_constants(&n, &with_targets, &twice),
            Err(FitError::DuplicateParameter(one))
        );

        let negative = Node::constant(-2) * Node::var("x");
        let constant = NodeIndex::new(&negative).id_at([0]).unwrap();
        let log = FitOptions {
            parameters: Parameters::Only(vec![Parameter::log(constant)]),
            ..FitOptions::default()
        };
        assert_eq!(
            fit_constants(&negative, &with_targets, &log),
            Err(FitError::NotPositive(constant))
        );

        let unknown: Node = "1 * z".parse().unwrap();
        assert_eq!(
            fit_constants(&unknown, &with_targets, &FitOptions::default()),
            Err(FitError::NoResiduals)
        );
    }

    #[test]
    fn constant_that_is_not_a_parameter_keeps_its_exact_value() {
        // Constant folding gives the constant one third, which has no
        // exact float value.
        let folded = |text: &str| {
            let mut n: Node = text.parse().unwrap();
            minicas_core::ast::fold(&mut n).unwrap();
            n
        };
        let n = folded("1 * x + 1 / 3");
        assert_eq!(Program::new(&n).constant_ids().len(), 2);
        let index = NodeIndex::new(&n);
        let options = FitOptions {
            parameters: Parameters::Only(vec![Parameter::linear(index.id_at([0, 0]).unwrap())]),
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 2.0 * x + 1.0 / 3.0), &options).unwrap();
        assert_eq!(report.expr, folded("2 * x + 1 / 3"));
    }

    #[test]
    fn single_precision_fits_to_the_rounding_error_of_f32() {
        let n: Node = "1 / (x + 4)".parse().unwrap();
        let options = FitOptions {
            precision: Precision::Single,
            ..FitOptions::default()
        };
        let report = fit_constants(&n, &batch(&XS, |x| 4.0 / (x + 5.0)), &options).unwrap();
        assert!(report.final_loss < 1e-9, "{}", report.final_loss);
        assert!((constant_at(&report.expr, &[0]) - 4.0).abs() < 1e-3);
        assert!((constant_at(&report.expr, &[1, 1]) - 5.0).abs() < 1e-3);
    }

    #[test]
    fn fit_does_not_accept_constants_that_lose_samples() {
        // A step to a constant of zero gives a division by zero.
        let n: Node = "x / 1".parse().unwrap();
        let report = fit_constants(&n, &batch(&XS, |x| x / 2.0), &FitOptions::default()).unwrap();
        assert!(close(constant_at(&report.expr, &[1]), 2.0));
    }
}

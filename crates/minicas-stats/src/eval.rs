//! The evaluation of a program with floats.
use crate::batch::Batch;
use crate::float::Float;
use crate::program::{ErrorKind, NodeValue, Op, Program};
use minicas_core::ast::{BinaryOp, CmpOp, NodeId, UnaryOp};

/// Evaluates a [Program] for the samples of a batch with floats of the
/// type `F`. Get an evaluator from [Program::evaluator].
///
/// The evaluator holds the columns of the batch as floats of the type `F`,
/// and the buffers for the values and the derivatives of the nodes. An
/// evaluation of a sample allocates no memory, so a loop can evaluate the
/// same samples many times with different constants.
///
/// The evaluation follows [Node::trace](minicas_core::ast::Node::trace):
/// an operation evaluates all of its operands, the error of the left
/// operand has priority, and a piecewise function evaluates only the
/// selected branch. The results differ from the exact evaluation in these
/// ways:
///
/// - Each value is rounded to the float type.
/// - A result that is too large for the float type is an overflow error.
/// - `==` compares the rounded values.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, NodeValue, Program};
/// let n: Node = "{2 * x if x > 0; otherwise 0}".parse().unwrap();
/// let batch = Batch::new([("x", vec![-1.0, 3.0])])
///     .unwrap()
///     .with_targets(vec![0.0, 9.0])
///     .unwrap();
/// let program = Program::new(&n);
/// let constants: Vec<f32> = program.constants(&n).unwrap();
/// let mut evaluator = program.evaluator::<f32>(&batch);
///
/// // The second sample selects the branch `2 * x`.
/// let forward = evaluator.forward(1, &constants).unwrap();
/// assert_eq!(forward.root(), NodeValue::Real(6.0));
/// assert_eq!(forward.residual(), Some(3.0));
///
/// // The derivative of the root with respect to the constant 2 is x.
/// let two = program.index().id_at([0, 0]).unwrap();
/// let backward = forward.backward();
/// assert_eq!(backward.sensitivity(two), Some(3.0));
/// ```
#[derive(Debug, Clone)]
pub struct Evaluator<'a, F> {
    program: &'a Program,
    /// The column of each variable of the program. `None` for a variable
    /// that the batch does not have.
    columns: Vec<Option<Vec<F>>>,
    targets: Option<Vec<F>>,
    sample_count: usize,
    /// The value of each node for the last sample, in pre-order.
    values: Vec<NodeValue<F>>,
    /// The buffer for the derivative of the root with respect to each
    /// node.
    sensitivities: Vec<Option<F>>,
}

impl Program {
    /// Returns an evaluator of the program for the samples of the batch.
    /// The evaluator converts the columns of the batch to the float type
    /// one time.
    ///
    /// A variable that the batch does not have gives an
    /// [ErrorKind::UnknownIdent] error for each sample.
    pub fn evaluator<F: Float>(&self, batch: &Batch) -> Evaluator<'_, F> {
        let convert = |column: &[f64]| column.iter().map(|x| F::from_f64(*x)).collect();
        Evaluator {
            program: self,
            columns: self
                .variables()
                .map(|name| batch.column(name).map(convert))
                .collect(),
            targets: batch.targets().map(convert),
            sample_count: batch.sample_count(),
            values: vec![NodeValue::NotReached; self.index().node_count()],
            sensitivities: vec![None; self.index().node_count()],
        }
    }
}

impl<F: Float> Evaluator<'_, F> {
    /// Returns the number of samples.
    pub fn sample_count(&self) -> usize {
        self.sample_count
    }

    /// Evaluates the program for the sample at `row`. `constants` has one
    /// value for each identifier in [Program::constant_ids].
    ///
    /// Returns `None` if the evaluator has no sample at `row`, or if the
    /// number of constants is wrong.
    pub fn forward(&mut self, row: usize, constants: &[F]) -> Option<Forward<'_, F>> {
        if row >= self.sample_count || constants.len() != self.program.constant_ids().len() {
            return None;
        }
        self.values.fill(NodeValue::NotReached);
        let sample = Sample {
            program: self.program,
            columns: &self.columns,
            constants,
            row,
        };
        sample.eval(self.program.index().root(), &mut self.values);
        Some(Forward {
            program: self.program,
            values: &self.values,
            sensitivities: &mut self.sensitivities,
            target: self.targets.as_deref().and_then(|t| t.get(row).copied()),
        })
    }
}

/// The values of the nodes of a program for one sample. See
/// [Evaluator::forward].
#[derive(Debug)]
pub struct Forward<'a, F> {
    program: &'a Program,
    values: &'a [NodeValue<F>],
    sensitivities: &'a mut [Option<F>],
    target: Option<F>,
}

impl<'a, F: Float> Forward<'a, F> {
    /// Returns the result of the root.
    pub fn root(&self) -> NodeValue<F> {
        self.values
            .first()
            .copied()
            .expect("an expression has at least one node")
    }

    /// Returns the result of the node, or `None` if the program has no
    /// node with the identifier.
    pub fn value(&self, id: NodeId) -> Option<NodeValue<F>> {
        self.values.get(id.index()).copied()
    }

    /// Returns the target minus the value of the root. Returns `None` if
    /// the batch has no targets or the root has no real value.
    pub fn residual(&self) -> Option<F> {
        self.target
            .zip(self.root().real())
            .map(|(target, value)| target - value)
    }

    /// Returns the left operand minus the right operand of the node, or
    /// `None` if the node does not have two operands with real values.
    /// This is the margin of a comparison.
    pub fn margin(&self, id: NodeId) -> Option<F> {
        self.program
            .real_operands(id, self.values)
            .map(|(lhs, rhs)| lhs - rhs)
    }

    /// Computes the derivative of the root with respect to each node.
    ///
    /// `abs`, `min` and `max` use a subgradient where they have no
    /// derivative. A piecewise function passes the derivative to the
    /// selected branch only.
    pub fn backward(self) -> Backward<'a, F> {
        self.program.backward(self.values, self.sensitivities);
        Backward {
            values: self.values,
            sensitivities: self.sensitivities,
            residual: self.residual(),
        }
    }
}

/// The values of the nodes of a program for one sample, and the derivative
/// of the root with respect to each node. See [Forward::backward].
#[derive(Debug, Clone, Copy)]
pub struct Backward<'a, F> {
    values: &'a [NodeValue<F>],
    sensitivities: &'a [Option<F>],
    residual: Option<F>,
}

impl<F: Float> Backward<'_, F> {
    /// Returns the result of the node, or `None` if the program has no
    /// node with the identifier.
    pub fn value(&self, id: NodeId) -> Option<NodeValue<F>> {
        self.values.get(id.index()).copied()
    }

    /// Returns the target minus the value of the root. Returns `None` if
    /// the batch has no targets or the root has no real value.
    pub fn residual(&self) -> Option<F> {
        self.residual
    }

    /// Returns the derivative of the root with respect to the node.
    /// Returns `None` for a node that has no real value, for a node that
    /// changes the root only through a condition, and for an identifier
    /// that the program does not have.
    pub fn sensitivity(&self, id: NodeId) -> Option<F> {
        self.sensitivities.get(id.index()).copied().flatten()
    }
}

/// The inputs of the evaluation of one sample.
struct Sample<'a, F> {
    program: &'a Program,
    columns: &'a [Option<Vec<F>>],
    constants: &'a [F],
    row: usize,
}

impl<F: Float> Sample<'_, F> {
    /// Evaluates the node and its subexpressions. Writes the result of
    /// each node that the evaluation uses to `values`, and returns the
    /// result of the node.
    fn eval(&self, id: NodeId, values: &mut [NodeValue<F>]) -> NodeValue<F> {
        let value = match (self.program.op(id), self.program.index().children(id)) {
            (Op::Const(position), _) => finite(self.constants[position]),
            (Op::Bool(b), _) => NodeValue::Bool(b),
            (Op::Variant(index), _) => NodeValue::Variant(index),
            (Op::Var(position), _) => match &self.columns[position] {
                // A value of the batch can be too large for the float type.
                Some(column) => finite(column[self.row]),
                None => origin(ErrorKind::UnknownIdent),
            },
            (Op::Unary(op), [a]) => unary(op, self.eval(*a, values)),
            (Op::Binary(op), [a, b]) => {
                // Evaluate the two operands, also if the left operand has
                // an error.
                let lhs = self.eval(*a, values);
                let rhs = self.eval(*b, values);
                binary(op, lhs, rhs)
            }
            (Op::Piecewise, operands) => self.piecewise(operands, values),
            // A batch has no column for the selector of an embedding.
            (Op::Embed, _) => origin(ErrorKind::UnknownIdent),
            (Op::Unary(_) | Op::Binary(_), _) => {
                unreachable!("a program gives one operand to a unary operation and two to a binary")
            }
        };
        values[id.index()] = value;
        value
    }

    /// Evaluates a piecewise function. `operands` holds the body and the
    /// condition of each branch, then the otherwise value. The conditions
    /// are evaluated in order up to the first that is true or has no
    /// boolean value.
    fn piecewise(&self, operands: &[NodeId], values: &mut [NodeValue<F>]) -> NodeValue<F> {
        let (otherwise, branches) = operands
            .split_last()
            .expect("a piecewise function has an otherwise value");
        branches
            .chunks_exact(2)
            .find_map(|branch| match self.eval(branch[1], values) {
                NodeValue::Bool(true) => Some(passed(self.eval(branch[0], values))),
                NodeValue::Bool(false) => None,
                NodeValue::Error { kind, .. } => Some(propagated(kind)),
                NodeValue::Real(_) | NodeValue::Variant(_) | NodeValue::NotReached => {
                    Some(origin(ErrorKind::UnexpectedType))
                }
            })
            .unwrap_or_else(|| passed(self.eval(*otherwise, values)))
    }
}

/// Returns an error that starts at the node.
fn origin<F>(kind: ErrorKind) -> NodeValue<F> {
    NodeValue::Error { kind, origin: true }
}

/// Returns an error that comes from an operand of the node.
fn propagated<F>(kind: ErrorKind) -> NodeValue<F> {
    NodeValue::Error {
        kind,
        origin: false,
    }
}

/// Returns the result of a node that has the result of one of its
/// operands. An error of the operand does not start at the node.
fn passed<F>(value: NodeValue<F>) -> NodeValue<F> {
    match value {
        NodeValue::Error { kind, .. } => propagated(kind),
        value => value,
    }
}

/// Returns the number as the result of a node, or an overflow error if the
/// number is NaN or infinite.
fn finite<F: Float>(x: F) -> NodeValue<F> {
    if x.is_finite() {
        NodeValue::Real(x)
    } else {
        origin(ErrorKind::Overflow)
    }
}

/// Returns the result of a unary operation.
fn unary<F: Float>(op: UnaryOp, a: NodeValue<F>) -> NodeValue<F> {
    match (op, a) {
        (_, NodeValue::Error { kind, .. }) => propagated(kind),
        (UnaryOp::Negate, NodeValue::Real(x)) => NodeValue::Real(-x),
        (UnaryOp::Negate, NodeValue::Bool(b)) => NodeValue::Bool(!b),
        (UnaryOp::Abs, NodeValue::Real(x)) => NodeValue::Real(x.abs()),
        (UnaryOp::Abs, NodeValue::Bool(_))
        | (_, NodeValue::Variant(_))
        | (_, NodeValue::NotReached) => origin(ErrorKind::UnexpectedType),
    }
}

/// Returns the result of a binary operation. The error of the left operand
/// has priority.
fn binary<F: Float>(op: BinaryOp, a: NodeValue<F>, b: NodeValue<F>) -> NodeValue<F> {
    match (op, a, b) {
        (_, NodeValue::Error { kind, .. }, _) | (_, _, NodeValue::Error { kind, .. }) => {
            propagated(kind)
        }
        (BinaryOp::PlusOrMinus, _, _) => origin(ErrorKind::Multiple),
        (BinaryOp::Cmp(op), NodeValue::Real(x), NodeValue::Real(y)) => {
            NodeValue::Bool(compare(op, x, y))
        }
        (BinaryOp::Cmp(op), NodeValue::Bool(x), NodeValue::Bool(y)) => {
            NodeValue::Bool(compare(op, x, y))
        }
        (op, NodeValue::Real(x), NodeValue::Real(y)) => {
            arithmetic(op, x, y).map_or_else(origin, finite)
        }
        _ => origin(ErrorKind::UnexpectedType),
    }
}

/// Returns the result of a comparison. `false` is less than `true`.
fn compare<T: PartialOrd>(op: CmpOp, x: T, y: T) -> bool {
    match op {
        CmpOp::Equals => x == y,
        CmpOp::LessThan(false) => x < y,
        CmpOp::LessThan(true) => x <= y,
        CmpOp::GreaterThan(false) => x > y,
        CmpOp::GreaterThan(true) => x >= y,
    }
}

/// Returns the result of an arithmetic operation on two numbers. The
/// result can be infinite.
///
/// # Errors
///
/// Returns the kind of the error that the exact evaluation gives for the
/// operands.
fn arithmetic<F: Float>(op: BinaryOp, x: F, y: F) -> Result<F, ErrorKind> {
    match op {
        BinaryOp::Add => Ok(x + y),
        BinaryOp::Sub => Ok(x - y),
        BinaryOp::Mul => Ok(x * y),
        BinaryOp::Div if y == F::ZERO => Err(ErrorKind::DivByZero),
        BinaryOp::Div => Ok(x / y),
        BinaryOp::Pow | BinaryOp::Root if y.fract() != F::ZERO => Err(ErrorKind::NonInteger),
        // A negative power of zero is a division by zero.
        BinaryOp::Pow if x == F::ZERO && y < F::ZERO => Err(ErrorKind::DivByZero),
        BinaryOp::Pow => Ok(power(x, y)),
        BinaryOp::Root => root(x, y),
        BinaryOp::Min => Ok(if x <= y { x } else { y }),
        BinaryOp::Max => Ok(if x >= y { x } else { y }),
        BinaryOp::Cmp(_) => Err(ErrorKind::UnexpectedType),
        BinaryOp::PlusOrMinus => Err(ErrorKind::Multiple),
    }
}

/// Returns `x` raised to the integer `exponent`.
fn power<F: Float>(x: F, exponent: F) -> F {
    let e = exponent.to_f64();
    if e.abs() <= f64::from(i32::MAX) {
        // The exponent is an integer in the range of an `i32`, so the cast
        // is exact.
        x.powi(e as i32)
    } else {
        x.powf(exponent)
    }
}

/// Returns the real root of `x` with the integer `index`.
///
/// # Errors
///
/// Returns [ErrorKind::DivByZero] if `index` is zero, or if `index` is
/// negative and `x` is zero. Returns [ErrorKind::NoRealValue] if `x` is
/// negative and `index` is even.
fn root<F: Float>(x: F, index: F) -> Result<F, ErrorKind> {
    let two = F::ONE + F::ONE;
    if index == F::ZERO {
        Err(ErrorKind::DivByZero)
    } else if index < F::ZERO {
        // A root with a negative index is the reciprocal of the root with
        // the positive index.
        match root(x, -index)? {
            r if r == F::ZERO => Err(ErrorKind::DivByZero),
            r => Ok(F::ONE / r),
        }
    } else if x < F::ZERO {
        // An odd root of a negative number is the negation of the root of
        // its absolute value. An even root of a negative number is not
        // real.
        if (index / two).fract() == F::ZERO {
            Err(ErrorKind::NoRealValue)
        } else {
            root(-x, index).map(|r| -r)
        }
    } else if index == two {
        Ok(x.sqrt())
    } else if index == two + F::ONE {
        Ok(x.cbrt())
    } else {
        Ok(x.powf(F::ONE / index))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use minicas_core::ast::Node;

    /// Returns the exact result and the float result of each node of the
    /// expression for one sample.
    fn both(expr: &str, vars: &[(&str, f64)]) -> (Vec<NodeValue<f64>>, Vec<NodeValue<f64>>) {
        let n: Node = expr.parse().unwrap();
        let batch = Batch::new(vars.iter().map(|(name, x)| (*name, vec![*x]))).unwrap();
        let program = Program::new(&n);
        let exact = program.run(&n, &batch.samples().next().unwrap()).values;
        let constants = program.constants(&n).unwrap();
        let mut evaluator = program.evaluator::<f64>(&batch);
        let forward = evaluator.forward(0, &constants).unwrap();
        let floats = program
            .index()
            .ids()
            .map(|id| forward.value(id).unwrap())
            .collect();
        (exact, floats)
    }

    /// Returns true if the two results are the same kind of result, and
    /// two real values are equal within the rounding error.
    fn agree(a: NodeValue<f64>, b: NodeValue<f64>) -> bool {
        match (a, b) {
            (NodeValue::Real(x), NodeValue::Real(y)) => (x - y).abs() <= 1e-12 * (1.0 + x.abs()),
            (a, b) => a == b,
        }
    }

    #[test]
    fn float_evaluation_agrees_with_exact_evaluation() {
        let vars = [("x", 1.5), ("y", -0.75), ("z", 2.25), ("w", 0.0)];
        [
            "x + y * z",
            "x - y / z",
            "(x + y) / (z - x)",
            "pow(x, 3) + pow(z, -2) * y",
            "pow(y, 3) - pow(w, 2)",
            "sqrt(z) * x",
            "root(z + x, 3)",
            "root(y, 3) + root(z, -2)",
            "|y| * x + |z|",
            "-(x * y) + z",
            "min(x, z) * max(y, x)",
            "{x * y if x > z; z * z if y < 0; otherwise x}",
            "{x if x == 1.5; otherwise y}",
            "{x if x >= z; y if y <= w; otherwise z}",
            // Errors, at their origin and in an operand.
            "1 + x / w",
            "x / w + y / w",
            "pow(w, -1) + x",
            "pow(x, y)",
            "root(x, w)",
            "root(w, -2)",
            "root(y, 2) * z",
            "x ± y",
            "x + unknown",
            "{x / w if y < 0; otherwise z}",
            "{x if x / w > 0; otherwise z}",
            "{1 if x < 0; otherwise 2} + {x / w if z > 0; otherwise 3}",
        ]
        .into_iter()
        .for_each(|expr| {
            let (exact, floats) = both(expr, &vars);
            assert_eq!(exact.len(), floats.len());
            exact.iter().zip(&floats).for_each(|(a, b)| {
                assert!(agree(*a, *b), "{expr}: exact {a:?}, float {b:?}");
            });
        });
    }

    #[test]
    fn sensitivities_agree_with_the_exact_pass() {
        let n: Node = "{x * pow(y, 2) / 3 if x > y; otherwise |x| - min(y, 2)}"
            .parse()
            .unwrap();
        let batch = Batch::new([("x", vec![2.5, -1.0]), ("y", vec![1.5, 4.0])]).unwrap();
        let program = Program::new(&n);
        let constants = program.constants(&n).unwrap();
        let mut evaluator = program.evaluator::<f64>(&batch);
        batch.samples().enumerate().for_each(|(row, sample)| {
            let exact = program.run(&n, &sample).sensitivities;
            let backward = evaluator.forward(row, &constants).unwrap().backward();
            let floats: Vec<_> = program
                .index()
                .ids()
                .map(|id| backward.sensitivity(id))
                .collect();
            assert_eq!(exact, floats);
        });
    }

    #[test]
    fn single_precision_gives_rounded_values() {
        let n: Node = "x / 3".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0])]).unwrap();
        let program = Program::new(&n);
        let mut evaluator = program.evaluator::<f32>(&batch);
        let forward = evaluator.forward(0, &[3.0]).unwrap();
        assert_eq!(forward.root(), NodeValue::Real(1.0f32 / 3.0));
    }

    #[test]
    fn result_too_large_for_the_float_type_is_an_overflow() {
        let n: Node = "x * x".parse().unwrap();
        let batch = Batch::new([("x", vec![1e30])]).unwrap();
        let program = Program::new(&n);
        let overflow = NodeValue::Error {
            kind: ErrorKind::Overflow,
            origin: true,
        };
        assert_eq!(
            program
                .evaluator::<f32>(&batch)
                .forward(0, &[])
                .unwrap()
                .root(),
            overflow
        );
        assert_eq!(
            program
                .evaluator::<f64>(&batch)
                .forward(0, &[])
                .unwrap()
                .root(),
            NodeValue::Real(1e30 * 1e30)
        );
    }

    #[test]
    fn variable_too_large_for_the_float_type_is_an_overflow() {
        let n: Node = "x".parse().unwrap();
        let batch = Batch::new([("x", vec![1e300])]).unwrap();
        let program = Program::new(&n);
        assert_eq!(
            program
                .evaluator::<f32>(&batch)
                .forward(0, &[])
                .unwrap()
                .root(),
            NodeValue::Error {
                kind: ErrorKind::Overflow,
                origin: true
            }
        );
    }

    #[test]
    fn nodes_of_a_branch_that_is_not_selected_are_not_reached() {
        let n: Node = "{x / 0 if x < 0; otherwise 2 * x}".parse().unwrap();
        let batch = Batch::new([("x", vec![3.0, -3.0])]).unwrap();
        let program = Program::new(&n);
        let constants = program.constants(&n).unwrap();
        let mut evaluator = program.evaluator::<f64>(&batch);
        let division = program.index().id_at([0]).unwrap();
        let otherwise = program.index().id_at([2]).unwrap();

        let forward = evaluator.forward(0, &constants).unwrap();
        assert_eq!(forward.value(division), Some(NodeValue::NotReached));
        assert_eq!(forward.root(), NodeValue::Real(6.0));
        // The buffers are used again for the next sample. The values of
        // the last sample do not stay.
        let forward = evaluator.forward(1, &constants).unwrap();
        assert_eq!(forward.value(otherwise), Some(NodeValue::NotReached));
        assert_eq!(
            forward.root(),
            NodeValue::Error {
                kind: ErrorKind::DivByZero,
                origin: false
            }
        );
    }

    #[test]
    fn forward_rejects_a_row_or_constants_that_do_not_exist() {
        let n: Node = "2 * x".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0])]).unwrap();
        let program = Program::new(&n);
        let mut evaluator = program.evaluator::<f64>(&batch);
        assert!(evaluator.forward(1, &[2.0]).is_none());
        assert!(evaluator.forward(0, &[]).is_none());
        assert!(evaluator.forward(0, &[2.0]).is_some());
    }

    #[test]
    fn margin_is_the_left_operand_minus_the_right_operand() {
        let n: Node = "{1 if x < 4; otherwise 0}".parse().unwrap();
        let batch = Batch::new([("x", vec![1.5])]).unwrap();
        let program = Program::new(&n);
        let constants = program.constants(&n).unwrap();
        let mut evaluator = program.evaluator::<f64>(&batch);
        let forward = evaluator.forward(0, &constants).unwrap();
        assert_eq!(
            forward.margin(program.index().id_at([1]).unwrap()),
            Some(-2.5)
        );
        assert_eq!(forward.margin(program.index().root()), None);
    }
}

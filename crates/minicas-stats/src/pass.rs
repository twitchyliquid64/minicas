//! The numeric evaluation of one sample: the value of each node as a
//! float, and the derivative of the root with respect to each node.
use crate::batch::Sample;
use minicas_core::TyValue;
use minicas_core::ast::{
    BinaryOp, EvalError, Node, NodeId, NodeIndex, Observation, Trace, UnaryOp,
};
use std::fmt;

/// The kind of an evaluation error, without the data of the error.
///
/// ```
/// # use minicas_core::ast::EvalError;
/// # use minicas_stats::ErrorKind;
/// assert_eq!(ErrorKind::from(&EvalError::DivByZero), ErrorKind::DivByZero);
/// assert_eq!(
///     ErrorKind::from(&EvalError::UnknownIdent("x".to_string())),
///     ErrorKind::UnknownIdent
/// );
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ErrorKind {
    /// See [EvalError::DivByZero].
    DivByZero,
    /// See [EvalError::NonInteger].
    NonInteger,
    /// See [EvalError::UnexpectedType].
    UnexpectedType,
    /// See [EvalError::UnknownIdent].
    UnknownIdent,
    /// See [EvalError::Multiple].
    Multiple,
    /// See [EvalError::UnboundedInterval].
    UnboundedInterval,
    /// See [EvalError::IndeterminatePredicate].
    IndeterminatePredicate,
    /// See [EvalError::NoRealValue].
    NoRealValue,
    /// See [EvalError::Overflow]. Also the kind for a value that is too
    /// large for a float.
    Overflow,
    /// See [EvalError::UnsupportedInterval].
    UnsupportedInterval,
}

impl From<&EvalError> for ErrorKind {
    fn from(e: &EvalError) -> Self {
        match e {
            EvalError::DivByZero => Self::DivByZero,
            EvalError::NonInteger => Self::NonInteger,
            EvalError::UnexpectedType(_) => Self::UnexpectedType,
            EvalError::UnknownIdent(_) => Self::UnknownIdent,
            EvalError::Multiple => Self::Multiple,
            EvalError::UnboundedInterval => Self::UnboundedInterval,
            EvalError::IndeterminatePredicate => Self::IndeterminatePredicate,
            EvalError::NoRealValue => Self::NoRealValue,
            EvalError::Overflow => Self::Overflow,
            EvalError::UnsupportedInterval => Self::UnsupportedInterval,
        }
    }
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::DivByZero => "division by zero",
            Self::NonInteger => "value that is not an integer",
            Self::UnexpectedType => "operand of an unexpected type",
            Self::UnknownIdent => "unknown variable",
            Self::Multiple => "more than one value",
            Self::UnboundedInterval => "unbounded interval",
            Self::IndeterminatePredicate => "indeterminate condition",
            Self::NoRealValue => "no real value",
            Self::Overflow => "overflow",
            Self::UnsupportedInterval => "unsupported interval evaluation",
        })
    }
}

/// The operator of a node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Op {
    Const,
    Var,
    Unary(UnaryOp),
    Binary(BinaryOp),
    Piecewise,
}

impl From<&Node> for Op {
    fn from(n: &Node) -> Self {
        match n {
            Node::Const(_) => Self::Const,
            Node::Var(_) => Self::Var,
            Node::Unary(u) => Self::Unary(u.op()),
            Node::Binary(b) => Self::Binary(b.op()),
            Node::Piecewise(_) => Self::Piecewise,
        }
    }
}

/// The structure of an expression, in the form that the numeric evaluation
/// uses: the index of the nodes and the operator of each node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Program {
    index: NodeIndex,
    /// The operator of each node, in pre-order.
    ops: Vec<Op>,
}

impl Program {
    /// Returns the program of the expression.
    pub(crate) fn new(expr: &Node) -> Self {
        Self {
            index: NodeIndex::new(expr),
            ops: expr.iter().map(Op::from).collect(),
        }
    }

    /// Returns the index of the nodes.
    pub(crate) fn index(&self) -> &NodeIndex {
        &self.index
    }

    /// Returns the operator of the node.
    pub(crate) fn op(&self, id: NodeId) -> Op {
        self.ops[id.index()]
    }

    /// Returns an iterator over the identifier and the operator of each
    /// node, in pre-order.
    pub(crate) fn ops(&self) -> impl Iterator<Item = (NodeId, Op)> {
        self.index.ids().zip(self.ops.iter().copied())
    }

    /// Evaluates the expression for the sample. `expr` must be the
    /// expression of the program, or an expression with the same structure
    /// and different constants.
    pub(crate) fn run(&self, expr: &Node, sample: &Sample<'_>) -> SamplePass {
        let trace = expr.trace(sample);
        let values: Vec<Num> = trace
            .iter()
            .map(|(id, observation)| match observation {
                Observation::Value(TyValue::Bool(b)) => Num::Bool(*b),
                Observation::Value(v) => match v.to_f64().filter(|x| x.is_finite()) {
                    Some(x) => Num::Real(x),
                    None => Num::Error {
                        kind: ErrorKind::Overflow,
                        origin: true,
                    },
                },
                Observation::Error(e) => Num::Error {
                    kind: e.into(),
                    origin: !self
                        .index
                        .children(id)
                        .iter()
                        .any(|child| matches!(trace.get(*child), Some(Observation::Error(_)))),
                },
                Observation::NotReached => Num::NotReached,
            })
            .collect();
        let residual = sample
            .target()
            .zip(values.first().and_then(Num::real))
            .map(|(target, value)| target - value);
        let sensitivities = self.sensitivities(&values);
        let rounding = self.rounding(&values);
        SamplePass {
            trace,
            values,
            sensitivities,
            rounding,
            residual,
        }
    }

    /// Returns the values of the operands of the node.
    pub(crate) fn operands(&self, id: NodeId, values: &[Num]) -> Vec<Num> {
        self.index
            .children(id)
            .iter()
            .map(|child| values[child.index()])
            .collect()
    }

    /// Returns the derivative of the root with respect to each node. The
    /// derivative is `None` for a node that has no real value, and for a
    /// node that changes the root only through a condition.
    fn sensitivities(&self, values: &[Num]) -> Vec<Option<f64>> {
        let mut out = vec![None; values.len()];
        if let (Some(root), Some(Num::Real(_))) = (out.first_mut(), values.first()) {
            *root = Some(1.0);
        }
        // Pre-order visits a node before its subexpressions, so the
        // derivative of a node is known before its operands need it.
        for id in self.index.ids() {
            let Some(sensitivity) = out[id.index()] else {
                continue;
            };
            let operands = self.operands(id, values);
            self.index
                .children(id)
                .iter()
                .zip(partials(self.op(id), values[id.index()], &operands))
                .filter(|(child, _)| matches!(values[child.index()], Num::Real(_)))
                .for_each(|(child, partial)| {
                    out[child.index()] = partial.map(|p| sensitivity * p).filter(|s| s.is_finite());
                });
        }
        out
    }

    /// Returns an estimate of the absolute rounding error of each node, if
    /// floats with 53 bits evaluate the expression. Each arithmetic
    /// operation adds a relative error of one unit in the last place, and
    /// passes on the errors of its operands, scaled by its partial
    /// derivatives. The estimate is `None` for a node with no real value.
    fn rounding(&self, values: &[Num]) -> Vec<Option<f64>> {
        let mut out = vec![None; values.len()];
        // Reverse pre-order visits the subexpressions of a node before the
        // node.
        for id in self.index.ids().rev() {
            let Num::Real(value) = values[id.index()] else {
                continue;
            };
            let op = self.op(id);
            let operands = self.operands(id, values);
            let passed: f64 = self
                .index
                .children(id)
                .iter()
                .zip(partials(op, values[id.index()], &operands))
                .filter_map(|(child, partial)| Some(partial?.abs() * out[child.index()]?))
                .filter(|e: &f64| e.is_finite())
                .sum();
            let own = match op {
                Op::Binary(
                    BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Pow
                    | BinaryOp::Root,
                ) => f64::EPSILON * value.abs(),
                _ => 0.0,
            };
            out[id.index()] = Some(own + passed);
        }
        out
    }
}

/// The value of a node for one sample, as a float.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Num {
    Real(f64),
    Bool(bool),
    /// The node has no value. `origin` is true if no operand of the node
    /// has an error, so the error starts at this node.
    Error {
        kind: ErrorKind,
        origin: bool,
    },
    NotReached,
}

impl Num {
    /// Returns the value if it is a real number.
    pub(crate) fn real(&self) -> Option<f64> {
        match self {
            Self::Real(x) => Some(*x),
            _ => None,
        }
    }
}

/// The evaluation of an expression for one sample.
#[derive(Debug, Clone)]
pub(crate) struct SamplePass {
    /// The exact result of each node.
    pub(crate) trace: Trace,
    /// The value of each node, in pre-order.
    pub(crate) values: Vec<Num>,
    /// The derivative of the root with respect to each node.
    pub(crate) sensitivities: Vec<Option<f64>>,
    /// The estimate of the absolute rounding error of each node.
    pub(crate) rounding: Vec<Option<f64>>,
    /// The target minus the value of the root. `None` if the batch has no
    /// targets or the root has no real value.
    pub(crate) residual: Option<f64>,
}

/// Returns the index of the operand that a piecewise function selects, or
/// `None` if a condition has no boolean value. The operands are the body
/// and the condition of each branch, then the otherwise value.
pub(crate) fn selected_operand(operands: &[Num]) -> Option<usize> {
    let mut branches = operands.chunks_exact(2);
    branches
        .position(|branch| matches!(branch, [_, Num::Bool(true)]))
        .map(|branch| 2 * branch)
        .or_else(|| {
            operands
                .chunks_exact(2)
                .all(|branch| matches!(branch, [_, Num::Bool(false)]))
                .then(|| operands.len().saturating_sub(1))
        })
}

/// Returns the partial derivative of the node with respect to each of its
/// operands. A derivative is `None` if it does not exist or if the operand
/// is not a real number.
///
/// `abs`, `min` and `max` use a subgradient where they have no derivative.
/// A piecewise function has the derivative 1 for the selected branch.
pub(crate) fn partials(op: Op, value: Num, operands: &[Num]) -> Vec<Option<f64>> {
    let none = || vec![None; operands.len()];
    let Num::Real(value) = value else {
        return none();
    };
    match (op, operands) {
        (Op::Unary(UnaryOp::Negate), [Num::Real(_)]) => vec![Some(-1.0)],
        (Op::Unary(UnaryOp::Abs), [Num::Real(a)]) => vec![Some(if *a > 0.0 {
            1.0
        } else if *a < 0.0 {
            -1.0
        } else {
            0.0
        })],
        (Op::Binary(op), [Num::Real(a), Num::Real(b)]) => {
            let (lhs, rhs) = binary_partials(op, *a, *b, value);
            [lhs, rhs]
                .into_iter()
                .map(|p| p.filter(|p| p.is_finite()))
                .collect()
        }
        (Op::Piecewise, operands) => {
            let selected = selected_operand(operands);
            operands
                .iter()
                .enumerate()
                .map(|(i, _)| (Some(i) == selected).then_some(1.0))
                .collect()
        }
        _ => none(),
    }
}

/// Returns the partial derivatives of a binary operation with the operands
/// `a` and `b` and the result `value`.
fn binary_partials(op: BinaryOp, a: f64, b: f64, value: f64) -> (Option<f64>, Option<f64>) {
    match op {
        BinaryOp::Add => (Some(1.0), Some(1.0)),
        BinaryOp::Sub => (Some(1.0), Some(-1.0)),
        BinaryOp::Mul => (Some(b), Some(a)),
        BinaryOp::Div => (Some(1.0 / b), Some(-a / (b * b))),
        // d/da a^b = b * a^(b-1), and d/db a^b = a^b * ln(a) for a > 0.
        BinaryOp::Pow => (Some(b * a.powf(b - 1.0)), (a > 0.0).then(|| value * a.ln())),
        // The root is a^(1/b). d/da = a^(1/b) / (b * a), and
        // d/db = -a^(1/b) * ln(a) / b^2 for a > 0.
        BinaryOp::Root => (
            Some(value / (b * a)),
            (a > 0.0).then(|| -value * a.ln() / (b * b)),
        ),
        BinaryOp::Min => {
            let lhs = a <= b;
            (
                Some(f64::from(u8::from(lhs))),
                Some(f64::from(u8::from(!lhs))),
            )
        }
        BinaryOp::Max => {
            let lhs = a >= b;
            (
                Some(f64::from(u8::from(lhs))),
                Some(f64::from(u8::from(!lhs))),
            )
        }
        // A comparison has a boolean value, so it has no derivative. `±`
        // has more than one value.
        BinaryOp::Cmp(_) | BinaryOp::PlusOrMinus => (None, None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Batch;

    /// Evaluates the expression for one sample with the given variables.
    fn run(expr: &str, vars: &[(&str, f64)]) -> (Program, SamplePass) {
        let n: Node = expr.parse().unwrap();
        let batch = Batch::new(vars.iter().map(|(name, x)| (*name, vec![*x]))).unwrap();
        let program = Program::new(&n);
        let pass = program.run(&n, &batch.samples().next().unwrap());
        (program, pass)
    }

    /// Returns the derivative of the expression with respect to the
    /// variable, by a central finite difference.
    fn finite_difference(expr: &str, vars: &[(&str, f64)], var: &str) -> f64 {
        let h = 1e-6;
        let root = |shift: f64| {
            let shifted: Vec<(&str, f64)> = vars
                .iter()
                .map(|(name, x)| (*name, if *name == var { x + shift } else { *x }))
                .collect();
            run(expr, &shifted).1.values[0].real().unwrap()
        };
        (root(h) - root(-h)) / (2.0 * h)
    }

    /// Returns the sum of the sensitivities of each occurrence of the
    /// variable.
    fn sensitivity_of(expr: &str, vars: &[(&str, f64)], var: &str) -> f64 {
        let n: Node = expr.parse().unwrap();
        let (_, pass) = run(expr, vars);
        n.iter()
            .zip(&pass.sensitivities)
            .filter(|(sub, _)| sub.as_var().is_some_and(|v| v.ident() == var))
            .filter_map(|(_, s)| *s)
            .sum()
    }

    #[test]
    fn sensitivities_agree_with_finite_differences() {
        let vars = [("x", 1.5), ("y", -0.75), ("z", 2.25)];
        [
            "x + y * z",
            "x - y / z",
            "x * x * y",
            "(x + y) / (z - x)",
            "pow(x, 3) + pow(z, 2) * y",
            "sqrt(z) * x",
            "root(z + x, 3)",
            "|y| * x + |z|",
            "-(x * y) + z",
            "min(x, z) * max(y, x)",
            "{x * y if x > z; z * z if y < 0; otherwise x}",
            "pow(x + z, 2) / |y - z|",
        ]
        .into_iter()
        .for_each(|expr| {
            vars.iter().for_each(|(var, _)| {
                let expected = finite_difference(expr, &vars, var);
                let found = sensitivity_of(expr, &vars, var);
                assert!(
                    (expected - found).abs() < 1e-5 * (1.0 + expected.abs()),
                    "d({expr})/d{var}: expected {expected}, found {found}"
                );
            });
        });
    }

    #[test]
    fn root_has_sensitivity_one() {
        let (_, pass) = run("x * 2", &[("x", 3.0)]);
        assert_eq!(pass.sensitivities[0], Some(1.0));
    }

    #[test]
    fn nodes_under_a_condition_have_no_sensitivity() {
        let (program, pass) = run("{x if x + 1 > 0; otherwise 2}", &[("x", 3.0)]);
        let condition = program.index().id_at([1]).unwrap();
        let in_condition = program.index().id_at([1, 0, 0]).unwrap();
        assert_eq!(pass.sensitivities[condition.index()], None);
        assert_eq!(pass.sensitivities[in_condition.index()], None);
        // The selected body has the sensitivity of the piecewise function.
        let body = program.index().id_at([0]).unwrap();
        assert_eq!(pass.sensitivities[body.index()], Some(1.0));
        // The otherwise value is not reached.
        let otherwise = program.index().id_at([2]).unwrap();
        assert_eq!(pass.values[otherwise.index()], Num::NotReached);
        assert_eq!(pass.sensitivities[otherwise.index()], None);
    }

    #[test]
    fn error_at_the_root_gives_no_sensitivities_and_no_residual() {
        let n: Node = "x / (x - 1)".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0])])
            .unwrap()
            .with_targets(vec![5.0])
            .unwrap();
        let program = Program::new(&n);
        let pass = program.run(&n, &batch.samples().next().unwrap());
        assert_eq!(
            pass.values[0],
            Num::Error {
                kind: ErrorKind::DivByZero,
                origin: true
            }
        );
        assert!(pass.sensitivities.iter().all(Option::is_none));
        assert_eq!(pass.residual, None);
    }

    #[test]
    fn propagated_error_is_not_an_origin() {
        let (program, pass) = run("1 + x / 0", &[("x", 1.0)]);
        let division = program.index().id_at([1]).unwrap();
        assert_eq!(
            pass.values[0],
            Num::Error {
                kind: ErrorKind::DivByZero,
                origin: false
            }
        );
        assert_eq!(
            pass.values[division.index()],
            Num::Error {
                kind: ErrorKind::DivByZero,
                origin: true
            }
        );
    }

    #[test]
    fn residual_is_the_target_minus_the_root() {
        let n: Node = "2x".parse().unwrap();
        let batch = Batch::new([("x", vec![3.0])])
            .unwrap()
            .with_targets(vec![10.0])
            .unwrap();
        let pass = Program::new(&n).run(&n, &batch.samples().next().unwrap());
        assert_eq!(pass.residual, Some(4.0));
    }

    #[test]
    fn rounding_estimate_is_large_for_a_cancellation() {
        let vars = [("x", 1.0 + 1e-6), ("y", 1.0)];
        let relative = |expr: &str| {
            let (_, pass) = run(expr, &vars);
            pass.rounding[0].unwrap() / pass.values[0].real().unwrap().abs()
        };
        let expanded = relative("x * x - y * y");
        let factored = relative("(x - y) * (x + y)");
        assert!(factored < 10.0 * f64::EPSILON);
        assert!(expanded > 1e4 * factored);
    }

    #[test]
    fn leaves_have_no_rounding_error() {
        let (_, pass) = run("x + 1", &[("x", 0.1)]);
        assert_eq!(pass.rounding[1], Some(0.0));
        assert_eq!(pass.rounding[2], Some(0.0));
        assert!(pass.rounding[0].unwrap() > 0.0);
    }

    #[test]
    fn selected_operand_follows_the_conditions() {
        let (t, f, x) = (Num::Bool(true), Num::Bool(false), Num::Real(1.0));
        assert_eq!(
            selected_operand(&[Num::NotReached, f, x, t, Num::NotReached]),
            Some(2)
        );
        assert_eq!(selected_operand(&[Num::NotReached, f, x]), Some(2));
        let error = Num::Error {
            kind: ErrorKind::DivByZero,
            origin: true,
        };
        assert_eq!(
            selected_operand(&[Num::NotReached, error, Num::NotReached]),
            None
        );
    }
}

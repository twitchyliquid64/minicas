use crate::ast::{EvalContext, EvalContextInterval, EvalError, EvalIter, IntervalIter, Node};
use crate::{Ty, TyValue};
use std::fmt;

/// UnaryOp enumerates the types of unary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Negate,
    Abs,
}

impl UnaryOp {
    /// Returns true if the given type is valid as an operand for this operation.
    pub(crate) fn descendant_compatible(&self, ty: Option<Ty>) -> bool {
        use Ty::*;
        use UnaryOp::*;
        match (self, ty) {
            (Negate, Some(Bool) | Some(Rational) | None) => true,
            (Abs, Some(Rational) | None) => true,
            (Abs, Some(Bool)) => false,
            // No unary operator accepts a variant of an enumeration.
            (Negate | Abs, Some(Enum(_))) => false,
        }
    }
}

impl fmt::Display for UnaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use UnaryOp::*;
        match self {
            Negate => write!(f, "-"),
            Abs => write!(f, "abs"),
        }
    }
}

/// AST object representing an operation over a single operand.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Unary {
    pub op: UnaryOp,
    pub val: Box<Node>,
}

impl Unary {
    /// Constructs a new unary node.
    pub fn new<V: Into<Node>>(op: UnaryOp, operand: V) -> Self {
        Self {
            op,
            val: Box::new(operand.into()),
        }
    }
    /// Constructs a new negation node.
    pub fn negate<V: Into<Node>>(operand: V) -> Self {
        Self {
            op: UnaryOp::Negate,
            val: Box::new(operand.into()),
        }
    }
    /// Constructs a new absolute value node.
    pub fn abs<V: Into<Node>>(operand: V) -> Self {
        Self {
            op: UnaryOp::Abs,
            val: Box::new(operand.into()),
        }
    }

    /// Returns the type of the value execution yields.
    pub(crate) fn returns(&self) -> Option<Ty> {
        self.val.returns()
    }

    /// Returns the unary operation this node represents.
    pub fn op(&self) -> UnaryOp {
        self.op
    }

    /// Returns a reference to the operand.
    pub fn operand(&self) -> &Node {
        &self.val
    }
    /// Returns a mutable reference to the operand.
    pub fn operand_mut(&mut self) -> &mut Node {
        &mut self.val
    }

    /// Returns the result of the operation for the value of the operand.
    pub(crate) fn eval_op(op: UnaryOp, v: TyValue) -> Result<TyValue, EvalError> {
        use num::Signed;
        match (op, v) {
            (UnaryOp::Negate, TyValue::Rational(r)) => Ok(TyValue::Rational(-r)),
            (UnaryOp::Negate, TyValue::Bool(b)) => Ok(TyValue::Bool(!b)),
            (UnaryOp::Abs, TyValue::Rational(r)) => Ok(TyValue::Rational(r.abs())),
            (UnaryOp::Abs, TyValue::Bool(_)) => Err(EvalError::UnexpectedType(vec![Ty::Bool])),
            (_, v @ TyValue::Variant(_)) => Err(EvalError::UnexpectedType(vec![v.ty()])),
        }
    }

    /// Computes a single finite solution, if possible.
    pub(crate) fn finite_eval<C: EvalContext + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<TyValue, EvalError> {
        Self::eval_op(self.op, self.val.finite_eval(ctx)?)
    }

    pub(crate) fn eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<EvalIter<'_>, EvalError> {
        use UnaryOp::*;
        let iter = self.val.eval(ctx)?;
        Ok(Box::new(iter.map(|v| match self.op {
            Negate => match v {
                Ok(TyValue::Rational(r)) => Ok(TyValue::Rational(-r)),
                Ok(TyValue::Bool(b)) => Ok(TyValue::Bool(!b)),
                Ok(v @ TyValue::Variant(_)) => Err(EvalError::UnexpectedType(vec![v.ty()])),
                Err(e) => Err(e),
            },
            Abs => {
                use num::Signed;
                match v {
                    Ok(TyValue::Rational(r)) => Ok(TyValue::Rational(r.abs())),
                    Ok(TyValue::Bool(_)) => Err(EvalError::UnexpectedType(vec![Ty::Bool])),
                    Ok(v @ TyValue::Variant(_)) => Err(EvalError::UnexpectedType(vec![v.ty()])),
                    Err(e) => Err(e),
                }
            }
        })))
    }

    pub(crate) fn eval_interval<C: EvalContextInterval + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<IntervalIter<'_>, EvalError> {
        use UnaryOp::*;
        let iter = self.val.eval_interval(ctx)?;
        Ok(Box::new(iter.map(|res| match res {
            Ok((min, max)) => match self.op {
                Negate => match (min, max) {
                    (TyValue::Rational(min), TyValue::Rational(max)) => {
                        Ok((TyValue::Rational(-max), TyValue::Rational(-min)))
                    }
                    (min, max) => Err(EvalError::UnexpectedType(vec![min.ty(), max.ty()])),
                },
                Abs => {
                    use num::Signed;
                    match (min, max) {
                        (TyValue::Rational(min), TyValue::Rational(max)) => {
                            use num::rational::BigRational;
                            let zero = BigRational::from_integer(0.into());

                            if min >= zero {
                                // already correct
                                Ok((TyValue::Rational(min), TyValue::Rational(max)))
                            } else if max < zero {
                                Ok((TyValue::Rational(-max), TyValue::Rational(-min)))
                            } else {
                                Ok((
                                    TyValue::Rational(-min.clone()),
                                    TyValue::Rational(min.abs().max(max.abs())),
                                ))
                            }
                        }
                        (min, max) => Err(EvalError::UnexpectedType(vec![min.ty(), max.ty()])),
                    }
                }
            },
            Err(e) => Err(e),
        })))
    }

    /// Returns the binding power of the node when it is printed. See
    /// [Node::binding_power].
    pub(crate) fn binding_power(&self) -> usize {
        use crate::ast::print::*;
        match self.op {
            UnaryOp::Negate => NEGATION,
            UnaryOp::Abs => ATOM,
        }
    }

    /// Returns the expression as text. The text has parentheses if the
    /// binding power of the node is less than `min_power`.
    pub(crate) fn pretty_str(&self, min_power: Option<usize>) -> String {
        let power = self.binding_power();
        let text = match self.op {
            UnaryOp::Negate => format!("{}{}", self.op, self.val.pretty_str(Some(power))),
            UnaryOp::Abs => format!("|{}|", self.val.pretty_str(None)),
        };
        crate::ast::print::parenthesize(text, power, min_power)
    }
}

impl fmt::Display for Unary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.pretty_str(None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negate_finite_eval() {
        assert_eq!(
            Unary::negate(TyValue::Bool(true)).finite_eval(&()),
            Ok(TyValue::Bool(false))
        );
        assert_eq!(
            Unary::negate::<TyValue>(2usize.into()).finite_eval(&()),
            Ok((-2isize).into())
        );
    }

    #[test]
    fn abs_finite_eval() {
        assert_eq!(
            Unary::abs(TyValue::from(-3)).finite_eval(&()),
            Ok(TyValue::from(3))
        );
        assert_eq!(
            Unary::abs(TyValue::from(3)).finite_eval(&()),
            Ok(TyValue::from(3))
        );
    }

    #[test]
    fn interval_eval() {
        use crate::ast::Node;

        assert_eq!(
            Node::try_from("-x")
                .unwrap()
                .eval_interval(&vec![("x", ((-10).into(), 12.into())),])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![((-12).into(), 10.into())]),
        );

        assert_eq!(
            Node::try_from("abs(x)")
                .unwrap()
                .eval_interval(&vec![("x", ((-10).into(), 12.into())),])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(10.into(), 12.into())]),
        );
    }
}

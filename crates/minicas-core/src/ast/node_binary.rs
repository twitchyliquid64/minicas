use crate::ast::{EvalContext, EvalContextInterval, EvalError, EvalIter, IntervalIter, Node};
use crate::{Ty, TyValue};
use itertools::Itertools;
use num::{BigInt, BigRational, CheckedDiv};
use std::fmt;

/// Returns the remainder of the floored division of `value` by `divisor`:
/// `value - divisor * floor(value / divisor)`.
///
/// The remainder is zero or has the sign of the divisor, and its magnitude
/// is less than the magnitude of the divisor.
///
/// # Errors
///
/// Returns [EvalError::DivByZero] if `divisor` is zero.
fn floored_rem(value: &BigRational, divisor: &BigRational) -> Result<BigRational, EvalError> {
    value
        .checked_div(divisor)
        .map(|quotient| value - divisor * quotient.floor())
        .ok_or(EvalError::DivByZero)
}

/// Returns the interval of `rem(x, divisor)` for `x` in the interval from
/// `min` to `max`.
///
/// # Errors
///
/// Returns [EvalError::DivByZero] if `divisor` is zero.
fn interval_rem(
    min: &BigRational,
    max: &BigRational,
    divisor: &BigRational,
) -> Result<(BigRational, BigRational), EvalError> {
    use num::Zero;
    let quotient = |x: &BigRational| x.checked_div(divisor).map(|q| q.floor());
    let (low, high) = quotient(min)
        .zip(quotient(max))
        .ok_or(EvalError::DivByZero)?;
    Ok(if low == high {
        // The floored quotient is the same for each operand in the
        // interval, so the remainder increases with the operand.
        (min - divisor * &low, max - divisor * &high)
    } else {
        // The interval contains a multiple of the divisor. The remainder
        // has each value from zero to the divisor, but not the divisor.
        let zero = BigRational::zero();
        (zero.clone().min(divisor.clone()), zero.max(divisor.clone()))
    })
}

/// Returns the real `index`-th root of `value`.
///
/// The result is exact if the numerator and the denominator of `value` are
/// perfect powers. Otherwise the result is the nearest `f64` value.
///
/// # Errors
///
/// Returns [EvalError::DivByZero] if `index` is zero, or if `index` is
/// negative and `value` is zero. Returns [EvalError::NoRealValue] if `value`
/// is negative and `index` is even. Returns [EvalError::Overflow] if `value`
/// is too large for an `f64`.
fn real_root(value: &BigRational, index: &BigInt) -> Result<BigRational, EvalError> {
    use num::{Integer, Signed, ToPrimitive, Zero};

    if index.is_zero() {
        return Err(EvalError::DivByZero);
    }
    if index.is_negative() {
        // A root with a negative index is the reciprocal of the root with the
        // positive index.
        let root = real_root(value, &-index)?;
        return if root.is_zero() {
            Err(EvalError::DivByZero)
        } else {
            Ok(root.recip())
        };
    }
    if value.is_negative() {
        // An odd root of a negative number is the negation of the root of
        // its absolute value. An even root of a negative number is not real.
        return if index.is_odd() {
            real_root(&-value, index).map(|root| -root)
        } else {
            Err(EvalError::NoRealValue)
        };
    }

    let exact = index.to_u32().and_then(|n| {
        let (numer, denom) = (value.numer().nth_root(n), value.denom().nth_root(n));
        (num::pow(numer.clone(), n as usize) == *value.numer()
            && num::pow(denom.clone(), n as usize) == *value.denom())
        .then(|| BigRational::new(numer, denom))
    });
    match exact {
        Some(root) => Ok(root),
        None => value
            .to_f64()
            .zip(index.to_f64())
            .map(|(v, n)| v.powf(n.recip()))
            .and_then(BigRational::from_float)
            .ok_or(EvalError::Overflow),
    }
}

/// The maximum size of the result of a power, in bits. A larger result is an
/// overflow. The limit stops a power such as `pow(3, pow(9, 9))` before it
/// uses all the memory.
const MAX_POWER_BITS: u64 = 1 << 24;

/// Returns `base` raised to the integer `exponent`.
///
/// # Errors
///
/// Returns [EvalError::DivByZero] if `base` is zero and `exponent` is
/// negative. Returns [EvalError::Overflow] if the result is larger than
/// [MAX_POWER_BITS].
fn rational_pow(base: &BigRational, exponent: &BigInt) -> Result<BigRational, EvalError> {
    use num::{Signed, ToPrimitive, Zero, traits::Pow};
    if base.is_zero() && exponent.is_negative() {
        return Err(EvalError::DivByZero);
    }
    // A base of 0, 1 or -1 has a result of the same size for each exponent.
    let bits = base.numer().bits().max(base.denom().bits());
    let too_large = bits > 1
        && exponent
            .magnitude()
            .to_u64()
            .is_none_or(|e| e.saturating_mul(bits) > MAX_POWER_BITS);
    if too_large {
        Err(EvalError::Overflow)
    } else {
        Ok(Pow::pow(base, exponent))
    }
}

/// CmpOp enumerations binary operations which compare values.
///
/// A contained bool indicates if the comparison is inclusive:
/// i.e. `LessThan(true)` means less than or equal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Equals,
    LessThan(bool),
    GreaterThan(bool),
}

/// BinaryOp enumerates the types of binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    /// Binary addition
    Add,
    /// Binary subtraction
    Sub,
    /// Binary plus or minus
    PlusOrMinus,
    /// Binary Multiplication
    Mul,
    /// Binary Division
    Div,
    /// Some kind of comparison
    Cmp(CmpOp),
    /// Power-of some integer
    Pow,
    /// Root of some integer
    Root,
    /// Minimum
    Min,
    /// Maximum
    Max,
    /// The remainder of the floored division of the left operand by the
    /// right operand: `a - b * floor(a / b)`. The remainder is zero or has
    /// the sign of the right operand.
    Rem,
}

impl BinaryOp {
    /// Returns true if the given not-None types are valid as operands for this operation.
    pub(crate) fn descendant_compatible(&self, lhs: Option<Ty>, rhs: Option<Ty>) -> bool {
        use BinaryOp::*;
        use Ty::*;
        match (self, lhs, rhs) {
            (Add | Sub | Mul | Div | PlusOrMinus, Some(Rational) | None, Some(Rational) | None) => {
                true
            }
            (Add | Sub | Mul | Div | PlusOrMinus, _, _) => false,
            (Pow | Root, Some(Rational) | None, Some(Rational) | None) => true,
            (Pow | Root, _, _) => false,
            (Min | Max | Rem, Some(Rational) | None, Some(Rational) | None) => true,
            (Min | Max | Rem, _, _) => false,
            (Cmp(CmpOp::Equals), Some(Rational) | None, Some(Rational) | None) => true,
            (Cmp(CmpOp::Equals), Some(Bool) | None, Some(Bool) | None) => true,
            (Cmp(CmpOp::Equals), _, _) => false,
            (Cmp(CmpOp::LessThan(_)), Some(Rational) | None, Some(Rational) | None) => true,
            (Cmp(CmpOp::LessThan(_)), _, _) => false,
            (Cmp(CmpOp::GreaterThan(_)), Some(Rational) | None, Some(Rational) | None) => true,
            (Cmp(CmpOp::GreaterThan(_)), _, _) => false,
        }
    }

    /// Returns whether the operator is left-associative, and its precedence.
    ///
    /// None is returned if precedence is unambiguous.
    pub(crate) fn parsing_precedence(&self) -> Option<(bool, usize)> {
        use BinaryOp::*;
        match self {
            Add => Some((true, 2)),
            Sub => Some((true, 2)),
            PlusOrMinus => Some((true, 2)),
            Mul => Some((true, 3)),
            Div => Some((true, 3)),
            Pow | Root | Min | Max | Rem => None,
            Cmp(CmpOp::Equals) => Some((true, 4)),
            Cmp(CmpOp::LessThan(_)) => Some((true, 4)),
            Cmp(CmpOp::GreaterThan(_)) => Some((true, 4)),
        }
    }

    /// Returns true if the operation is associative, or false otherwise.
    pub fn associative(&self) -> bool {
        use BinaryOp::*;
        matches!(self, Add | Mul)
    }

    /// Returns true if the operation is commutative, or false otherwise.
    pub fn commutative(&self) -> bool {
        use BinaryOp::*;
        matches!(self, Add | Mul | Min | Max)
    }
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use BinaryOp::*;
        match self {
            Add => write!(f, "+"),
            Sub => write!(f, "-"),
            PlusOrMinus => write!(f, "±"),
            Mul => write!(f, "*"),
            Div => write!(f, "/"),
            Pow => write!(f, "pow"),
            Root => write!(f, "root"),
            Min => write!(f, "min"),
            Max => write!(f, "max"),
            Rem => write!(f, "rem"),
            Cmp(CmpOp::Equals) => write!(f, "=="),
            Cmp(CmpOp::LessThan(false)) => write!(f, "<"),
            Cmp(CmpOp::LessThan(true)) => write!(f, "<="),
            Cmp(CmpOp::GreaterThan(false)) => write!(f, ">"),
            Cmp(CmpOp::GreaterThan(true)) => write!(f, ">="),
        }
    }
}

/// AST object representing an operation over two operands.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Binary {
    pub op: BinaryOp,
    pub lhs: Box<Node>,
    pub rhs: Box<Node>,
}

impl Binary {
    /// Constructs a new binary node for the specified operation.
    pub fn new<V1: Into<Node>, V2: Into<Node>>(op: BinaryOp, lhs: V1, rhs: V2) -> Self {
        Self {
            op,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new addition node.
    pub fn add<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Add,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new subtraction node.
    pub fn sub<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Sub,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new plus-or-minus node.
    pub fn plus_or_minus<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::PlusOrMinus,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new multiplication node.
    pub fn mul<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Mul,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new division node.
    pub fn div<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Div,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new power-of node.
    pub fn pow<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Pow,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new root node.
    pub fn root<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Root,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new min node.
    pub fn min<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Min,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new max node.
    pub fn max<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Max,
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Returns the remainder of the floored division of `lhs` by `rhs`.
    ///
    /// ```
    /// # use minicas_core::ast::{Binary, Node};
    /// let n: Node = Binary::rem(Node::var("x"), 3).into();
    /// assert_eq!(n, "rem(x, 3)".parse().unwrap());
    /// assert_eq!(n.finite_eval(&[("x", 7.into())]), Ok(1.into()));
    /// assert_eq!(n.finite_eval(&[("x", (-1).into())]), Ok(2.into()));
    /// ```
    pub fn rem<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self::new(BinaryOp::Rem, lhs, rhs)
    }
    /// Constructs a new equals node.
    pub fn equals<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Cmp(CmpOp::Equals),
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new less-than node.
    pub fn lt<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Cmp(CmpOp::LessThan(false)),
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new less-than-or-equal node.
    pub fn lte<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Cmp(CmpOp::LessThan(true)),
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new greater-than node.
    pub fn gt<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Cmp(CmpOp::GreaterThan(false)),
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }
    /// Constructs a new greater-than-or-equal node.
    pub fn gte<V1: Into<Node>, V2: Into<Node>>(lhs: V1, rhs: V2) -> Self {
        Self {
            op: BinaryOp::Cmp(CmpOp::GreaterThan(true)),
            lhs: Box::new(lhs.into()),
            rhs: Box::new(rhs.into()),
        }
    }

    /// Returns the type of the value execution yields.
    pub(crate) fn returns(&self) -> Option<Ty> {
        use BinaryOp::*;
        match self.op {
            Add => self.lhs.returns(),
            Sub => self.lhs.returns(),
            PlusOrMinus => self.lhs.returns(),
            Mul => self.lhs.returns(),
            Div => self.lhs.returns(),
            Pow => self.lhs.returns(),
            Root => self.lhs.returns(),
            Min => self.lhs.returns(),
            Max => self.lhs.returns(),
            Rem => self.lhs.returns(),
            Cmp(CmpOp::Equals) => Some(Ty::Bool),
            Cmp(CmpOp::LessThan(_)) => Some(Ty::Bool),
            Cmp(CmpOp::GreaterThan(_)) => Some(Ty::Bool),
        }
    }

    /// Returns the binary operation this node represents.
    pub fn op(&self) -> BinaryOp {
        self.op
    }

    /// Returns a reference to the left operand.
    pub fn lhs(&self) -> &Node {
        &self.lhs
    }
    /// Returns a reference to the right operand.
    pub fn rhs(&self) -> &Node {
        &self.rhs
    }
    /// Returns a mutable reference to the left operand.
    pub fn lhs_mut(&mut self) -> &mut Node {
        &mut self.lhs
    }
    /// Returns a mutable reference to the right operand.
    pub fn rhs_mut(&mut self) -> &mut Node {
        &mut self.rhs
    }

    /// Returns the result of the operation for the values of the operands.
    #[inline]
    pub(crate) fn eval_op(op: &BinaryOp, l: TyValue, r: TyValue) -> Result<TyValue, EvalError> {
        use BinaryOp::*;
        match (op, l, r) {
            (PlusOrMinus, _, _) => Err(EvalError::Multiple),

            (Add, TyValue::Rational(l), TyValue::Rational(r)) => Ok(TyValue::Rational(l + r)),
            (Add, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Sub, TyValue::Rational(l), TyValue::Rational(r)) => Ok(TyValue::Rational(l - r)),
            (Sub, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Mul, TyValue::Rational(l), TyValue::Rational(r)) => Ok(TyValue::Rational(l * r)),
            (Mul, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Div, TyValue::Rational(l), TyValue::Rational(r)) => match l.checked_div(&r) {
                Some(o) => Ok(TyValue::Rational(o)),
                None => Err(EvalError::DivByZero),
            },
            (Div, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Pow, TyValue::Rational(l), TyValue::Rational(r)) => {
                if r.is_integer() {
                    rational_pow(&l, r.numer()).map(TyValue::Rational)
                } else {
                    Err(EvalError::NonInteger)
                }
            }
            (Pow, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),
            (Root, TyValue::Rational(l), TyValue::Rational(r)) => {
                if r.is_integer() {
                    real_root(&l, r.numer()).map(TyValue::Rational)
                } else {
                    Err(EvalError::NonInteger)
                }
            }
            (Root, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Min, TyValue::Rational(l), TyValue::Rational(r)) => Ok(TyValue::Rational(l.min(r))),
            (Min, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),
            (Max, TyValue::Rational(l), TyValue::Rational(r)) => Ok(TyValue::Rational(l.max(r))),
            (Max, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),
            (Rem, TyValue::Rational(l), TyValue::Rational(r)) => {
                floored_rem(&l, &r).map(TyValue::Rational)
            }
            (Rem, lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Cmp(CmpOp::Equals), TyValue::Rational(l), TyValue::Rational(r)) => {
                Ok(TyValue::Bool(l == r))
            }
            (Cmp(CmpOp::Equals), TyValue::Bool(l), TyValue::Bool(r)) => Ok(TyValue::Bool(l == r)),
            (Cmp(CmpOp::Equals), lv, rv) => Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()])),

            (Cmp(CmpOp::LessThan(false)), TyValue::Rational(l), TyValue::Rational(r)) => {
                Ok(TyValue::Bool(l < r))
            }
            (Cmp(CmpOp::LessThan(false)), TyValue::Bool(l), TyValue::Bool(r)) => {
                Ok(TyValue::Bool(!l & r))
            }
            (Cmp(CmpOp::LessThan(false)), lv, rv) => {
                Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()]))
            }

            (Cmp(CmpOp::LessThan(true)), TyValue::Rational(l), TyValue::Rational(r)) => {
                Ok(TyValue::Bool(l <= r))
            }
            (Cmp(CmpOp::LessThan(true)), TyValue::Bool(l), TyValue::Bool(r)) => {
                Ok(TyValue::Bool(l <= r))
            }
            (Cmp(CmpOp::LessThan(true)), lv, rv) => {
                Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()]))
            }

            (Cmp(CmpOp::GreaterThan(false)), TyValue::Rational(l), TyValue::Rational(r)) => {
                Ok(TyValue::Bool(l > r))
            }
            (Cmp(CmpOp::GreaterThan(false)), TyValue::Bool(l), TyValue::Bool(r)) => {
                Ok(TyValue::Bool(l & !r))
            }
            (Cmp(CmpOp::GreaterThan(false)), lv, rv) => {
                Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()]))
            }

            (Cmp(CmpOp::GreaterThan(true)), TyValue::Rational(l), TyValue::Rational(r)) => {
                Ok(TyValue::Bool(l >= r))
            }
            (Cmp(CmpOp::GreaterThan(true)), TyValue::Bool(l), TyValue::Bool(r)) => {
                Ok(TyValue::Bool(l >= r))
            }
            (Cmp(CmpOp::GreaterThan(true)), lv, rv) => {
                Err(EvalError::UnexpectedType(vec![lv.ty(), rv.ty()]))
            }
        }
    }

    /// Computes a single finite solution, if possible.
    pub(crate) fn finite_eval<C: EvalContext + ?Sized>(&self, c: &C) -> Result<TyValue, EvalError> {
        Binary::eval_op(&self.op, self.lhs.finite_eval(c)?, self.rhs.finite_eval(c)?)
    }

    pub(crate) fn eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<EvalIter<'_>, EvalError> {
        let (l, r) = (
            self.lhs.eval(ctx)?.collect::<Result<Vec<_>, _>>()?,
            self.rhs.eval(ctx)?.collect::<Result<Vec<_>, _>>()?,
        );

        use BinaryOp::*;
        match self.op {
            PlusOrMinus => Ok(Box::new(l.into_iter().cartesian_product(r).flat_map(
                |(l, r)| {
                    [
                        Binary::eval_op(&BinaryOp::Add, l.clone(), r.clone()),
                        Binary::eval_op(&BinaryOp::Sub, l, r),
                    ]
                },
            ))),

            _ => Ok(Box::new(l.into_iter().cartesian_product(r).map(
                |(l, r)| match Binary::eval_op(&self.op, l, r) {
                    Ok(v) => Ok(v),
                    Err(e) => Err(e),
                },
            ))),
        }
    }

    pub(crate) fn eval_interval<C: EvalContextInterval + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<IntervalIter<'_>, EvalError> {
        let (l, r) = (
            self.lhs
                .eval_interval(ctx)?
                .collect::<Result<Vec<_>, _>>()?,
            self.rhs
                .eval_interval(ctx)?
                .collect::<Result<Vec<_>, _>>()?,
        );

        Ok(Box::new(l.into_iter().cartesian_product(r).flat_map(
            move |(l, r)| match self.op {
                BinaryOp::PlusOrMinus => vec![
                    interval_op(BinaryOp::Add, l.clone(), r.clone()),
                    interval_op(BinaryOp::Sub, l, r),
                ],
                op => vec![interval_op(op, l, r)],
            },
        )))
    }

    /// Returns true if the node is a product of a non-negative integer
    /// constant and a variable. The parser reads `2x` as such a product.
    fn is_coefficient_form(&self) -> bool {
        use num::Signed;
        self.op == BinaryOp::Mul
            && matches!(*self.rhs, Node::Var(_))
            && matches!(
                self.lhs.as_const().map(|c| c.value()),
                Some(TyValue::Rational(r)) if r.is_integer() && !r.is_negative()
            )
    }

    /// Returns the binding power of the node when it is printed. See
    /// [Node::binding_power].
    pub(crate) fn binding_power(&self) -> usize {
        use crate::ast::print::*;
        use BinaryOp::*;
        if self.is_coefficient_form() {
            return ATOM;
        }
        match self.op {
            Cmp(_) => COMPARISON,
            Add | Sub | PlusOrMinus => SUM,
            Mul | Div => PRODUCT,
            Pow | Root | Min | Max | Rem => ATOM,
        }
    }

    /// Returns the expression as text. The text has parentheses if the
    /// binding power of the node is less than `min_power`.
    pub(crate) fn pretty_str(&self, min_power: Option<usize>) -> String {
        let power = self.binding_power();
        let text = if self.is_coefficient_form() {
            format!("{}{}", self.lhs.pretty_str(None), self.rhs.pretty_str(None))
        } else if self.op.parsing_precedence().is_some() {
            // The infix operators are left-associative, so the right operand
            // needs parentheses if its binding power is equal. A negated
            // right operand also has parentheses, because `3 - (-5)` is
            // easier to read than `3 - -5`.
            let rhs_min = if self.rhs.binding_power() == crate::ast::print::NEGATION {
                crate::ast::print::ATOM
            } else {
                power + 1
            };
            format!(
                "{} {} {}",
                self.lhs.pretty_str(Some(power)),
                self.op,
                self.rhs.pretty_str(Some(rhs_min))
            )
        } else {
            format!(
                "{}({}, {})",
                self.op,
                self.lhs.pretty_str(None),
                self.rhs.pretty_str(None)
            )
        };
        crate::ast::print::parenthesize(text, power, min_power)
    }
}

impl fmt::Display for Binary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.pretty_str(None))
    }
}

/// Returns the interval of `op` applied to two intervals.
///
/// # Errors
///
/// Returns an [EvalError] if the result has no value for some operands in
/// the intervals, if a comparison is true for only part of the intervals,
/// or if the operation has no interval evaluation for the operands.
fn interval_op(
    op: BinaryOp,
    l: (TyValue, TyValue),
    r: (TyValue, TyValue),
) -> Result<(TyValue, TyValue), EvalError> {
    use BinaryOp::*;
    use num::Signed;
    match (op, l, r) {
        (
            Add,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) => Ok((
            TyValue::Rational(l_min + r_min),
            TyValue::Rational(l_max + r_max),
        )),
        (
            Sub,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) => Ok((
            TyValue::Rational(l_min - r_max),
            TyValue::Rational(l_max - r_min),
        )),
        (
            Mul,
            (TyValue::Rational(l1), TyValue::Rational(l2)),
            (TyValue::Rational(r1), TyValue::Rational(r2)),
        ) => Ok((
            TyValue::Rational(
                (l1.clone() * r1.clone())
                    .min(l1.clone() * r2.clone())
                    .min(l2.clone() * r1.clone())
                    .min(l2.clone() * r2.clone()),
            ),
            TyValue::Rational(
                (l1.clone() * r1.clone())
                    .max(l1.clone() * r2.clone())
                    .max(l2.clone() * r1.clone())
                    .max(l2.clone() * r2.clone()),
            ),
        )),

        (
            Div,
            (TyValue::Rational(l1), TyValue::Rational(l2)),
            (TyValue::Rational(r1), TyValue::Rational(r2)),
        ) => {
            let zero = BigRational::from_integer(0.into());
            // If denominator includes zero
            if r1 <= zero && r2 >= zero {
                if r1 == zero && r2 == zero {
                    return Err(EvalError::DivByZero);
                }

                if l1 == zero && l2 == zero {
                    return Ok((zero.clone().into(), zero.into()));
                }
                return Err(EvalError::UnboundedInterval);
            }

            let (a, b) = (l1, l2);
            let (c, d) = (r1, r2);

            // Case 1: [a,b] with a ≥ 0 and [c,d] with c > 0
            if a >= zero && c > zero {
                return Ok(((a / d).into(), (b / c).into()));
            }

            // Case 2: [a,b] with a ≥ 0 and [c,d] with d < 0
            if a >= zero && d < zero {
                return Ok(((b / d).into(), (a / c).into()));
            }

            // Case 3: [a,b] with b ≤ 0 and [c,d] with c > 0
            if b <= zero && c > zero {
                return Ok(((a / c).into(), (b / d).into()));
            }

            // Case 4: [a,b] with b ≤ 0 and [c,d] with d < 0
            if b <= zero && d < zero {
                return Ok(((b / c).into(), (a / d).into()));
            }

            // Case 5: [a,b] with a < 0 < b and [c,d] with c > 0
            if a < zero && b > zero && c > zero {
                return Ok(((a / c.clone()).into(), (b / c).into()));
            }

            // Case 6: [a,b] with a < 0 < b and [c,d] with d < 0
            if a < zero && b > zero && d < zero {
                return Ok(((b / d.clone()).into(), (a / d).into()));
            }

            unreachable!();
        }

        (
            Min,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) => Ok((
            TyValue::Rational(l_min.min(r_min)),
            TyValue::Rational(l_max.min(r_max)),
        )),
        (
            Max,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) => Ok((
            TyValue::Rational(l_min.max(r_min)),
            TyValue::Rational(l_max.max(r_max)),
        )),

        (
            Pow,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) if r_min == r_max && r_min.is_integer() => {
            interval_pow(l_min, l_max, &r_min.to_integer())
        }
        (
            Root,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) if r_min == r_max && r_min.is_integer() && r_min.is_positive() => {
            // A root with a positive index increases with its
            // operand, so the bounds of the operand give the
            // bounds of the result.
            let index = r_min.to_integer();
            Ok((
                TyValue::Rational(real_root(&l_min, &index)?),
                TyValue::Rational(real_root(&l_max, &index)?),
            ))
        }

        (
            Rem,
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) if r_min == r_max => interval_rem(&l_min, &l_max, &r_min)
            .map(|(min, max)| (TyValue::Rational(min), TyValue::Rational(max))),

        (
            Cmp(op),
            (TyValue::Rational(l_min), TyValue::Rational(l_max)),
            (TyValue::Rational(r_min), TyValue::Rational(r_max)),
        ) => interval_cmp(op, (&l_min, &l_max), (&r_min, &r_max))
            .map(|result| (result.into(), result.into())),

        _ => Err(EvalError::UnsupportedInterval),
    }
}

/// Returns the interval of `pow(x, exponent)` for `x` in the interval from
/// `min` to `max`.
///
/// # Errors
///
/// Returns [EvalError::DivByZero] if the exponent is negative and the
/// interval contains zero. Returns [EvalError::Overflow] if a bound of the
/// result is too large.
fn interval_pow(
    min: BigRational,
    max: BigRational,
    exponent: &BigInt,
) -> Result<(TyValue, TyValue), EvalError> {
    use num::{Integer, One, Signed, Zero};
    if exponent.is_zero() {
        return Ok((BigRational::one().into(), BigRational::one().into()));
    }
    let contains_zero = !min.is_positive() && !max.is_negative();
    if exponent.is_negative() && contains_zero {
        return Err(EvalError::DivByZero);
    }
    let magnitude = exponent.magnitude();
    let positive_exponent = exponent.abs();
    let (low, high) = (
        rational_pow(&min, &positive_exponent)?,
        rational_pow(&max, &positive_exponent)?,
    );
    // An even power has its minimum at zero if the interval contains zero.
    // Otherwise the power is monotonic on the interval.
    let (low, high) = match (magnitude.is_even(), contains_zero) {
        (true, true) => (BigRational::zero(), low.max(high)),
        _ => (low.clone().min(high.clone()), low.max(high)),
    };
    // A negative exponent gives the reciprocal. The interval does not
    // contain zero, so the reciprocal reverses the order of the bounds.
    Ok(if exponent.is_negative() {
        (
            TyValue::Rational(high.recip()),
            TyValue::Rational(low.recip()),
        )
    } else {
        (TyValue::Rational(low), TyValue::Rational(high))
    })
}

/// Returns the result of a comparison of each value in the interval `l`
/// with each value in the interval `r`.
///
/// # Errors
///
/// Returns [EvalError::IndeterminatePredicate] if the comparison is true for
/// some values in the intervals and false for other values.
fn interval_cmp(
    op: CmpOp,
    (l_min, l_max): (&BigRational, &BigRational),
    (r_min, r_max): (&BigRational, &BigRational),
) -> Result<bool, EvalError> {
    let (always, never) = match op {
        CmpOp::LessThan(false) => (l_max < r_min, l_min >= r_max),
        CmpOp::LessThan(true) => (l_max <= r_min, l_min > r_max),
        CmpOp::GreaterThan(false) => (l_min > r_max, l_max <= r_min),
        CmpOp::GreaterThan(true) => (l_min >= r_max, l_max < r_min),
        CmpOp::Equals => (
            l_min == l_max && r_min == r_max && l_min == r_min,
            l_max < r_min || l_min > r_max,
        ),
    };
    match (always, never) {
        (true, _) => Ok(true),
        (false, true) => Ok(false),
        (false, false) => Err(EvalError::IndeterminatePredicate),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn power_with_a_result_that_is_too_large_is_an_overflow() {
        let eval = |s: &str| Node::try_from(s).unwrap().finite_eval(&());
        assert_eq!(eval("pow(3, pow(9, 9))"), Err(EvalError::Overflow));
        assert_eq!(eval("pow(0.5, pow(9, 9))"), Err(EvalError::Overflow));
        assert_eq!(eval("pow(3, -pow(9, 9))"), Err(EvalError::Overflow));
        assert_eq!(eval("pow(pow(3, pow(9, 9)), 2)"), Err(EvalError::Overflow));
        // The result has the same size for each exponent.
        assert_eq!(eval("pow(1, pow(9, 9))"), Ok(1.into()));
        assert_eq!(eval("pow(-1, pow(9, 9))"), Ok((-1).into()));
        assert_eq!(eval("pow(0, pow(9, 9))"), Ok(0.into()));
        assert_eq!(eval("pow(0, -pow(9, 9))"), Err(EvalError::DivByZero));
        // A large result below the limit has a value.
        assert!(eval("pow(2, 100000)").is_ok());
    }

    #[test]
    fn interval_power_with_a_bound_that_is_too_large_is_an_overflow() {
        let n = Node::try_from("pow(x, 387420489)").unwrap();
        let result: Result<Vec<_>, _> = n
            .eval_interval(&[("x", (2.into(), 3.into()))])
            .and_then(|intervals| intervals.collect());
        assert_eq!(result, Err(EvalError::Overflow));
    }

    #[test]
    fn add_finite_eval() {
        assert_eq!(
            Binary::add::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok((5usize).into())
        );
    }
    #[test]
    fn sub_finite_eval() {
        assert_eq!(
            Binary::sub::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok((-1isize).into())
        );
    }
    #[test]
    fn mul_finite_eval() {
        assert_eq!(
            Binary::mul::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok((6usize).into())
        );
    }
    #[test]
    fn div_finite_eval() {
        assert_eq!(
            Binary::div::<TyValue, TyValue>(4usize.into(), 2usize.into()).finite_eval(&()),
            Ok((2usize).into())
        );
        assert_eq!(
            Binary::div::<TyValue, TyValue>(4usize.into(), 0usize.into()).finite_eval(&()),
            Err(EvalError::DivByZero)
        );
    }

    #[test]
    fn eq_finite_eval() {
        assert_eq!(
            Binary::equals::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok(false.into())
        );
        assert_eq!(
            Binary::equals::<TyValue, TyValue>(2usize.into(), 2usize.into()).finite_eval(&()),
            Ok(true.into())
        );
    }
    #[test]
    fn lt_finite_eval() {
        assert_eq!(
            Binary::lt::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok(true.into())
        );
        assert_eq!(
            Binary::lt::<TyValue, TyValue>(2usize.into(), 2usize.into()).finite_eval(&()),
            Ok(false.into())
        );
        assert_eq!(
            Binary::lte::<TyValue, TyValue>(2usize.into(), 2usize.into()).finite_eval(&()),
            Ok(true.into())
        );
    }
    #[test]
    fn gt_finite_eval() {
        assert_eq!(
            Binary::gt::<TyValue, TyValue>(3usize.into(), 2usize.into()).finite_eval(&()),
            Ok(true.into())
        );
        assert_eq!(
            Binary::gt::<TyValue, TyValue>(2usize.into(), 2usize.into()).finite_eval(&()),
            Ok(false.into())
        );
        assert_eq!(
            Binary::gte::<TyValue, TyValue>(2usize.into(), 2usize.into()).finite_eval(&()),
            Ok(true.into())
        );
    }

    #[test]
    fn pow_finite_eval() {
        assert_eq!(
            Binary::pow::<TyValue, TyValue>(2usize.into(), 3usize.into()).finite_eval(&()),
            Ok(8.into())
        );
    }
    #[test]
    fn root_finite_eval() {
        assert_eq!(
            Binary::root::<TyValue, TyValue>(9usize.into(), 2usize.into()).finite_eval(&()),
            Ok(3.into())
        );
        assert_eq!(
            Binary::root::<TyValue, TyValue>(8usize.into(), 3usize.into()).finite_eval(&()),
            Ok(2.into())
        );
    }
    #[test]
    fn min_max_finite_eval() {
        assert_eq!(
            Binary::min::<TyValue, TyValue>(9usize.into(), 2usize.into()).finite_eval(&()),
            Ok(2.into())
        );
        assert_eq!(
            Binary::max::<TyValue, TyValue>(8usize.into(), 3usize.into()).finite_eval(&()),
            Ok(8.into())
        );
    }

    /// Returns the intervals of the expression for the intervals of the
    /// variables.
    fn intervals(
        expression: &str,
        ctx: &[(&str, (i32, i32))],
    ) -> Result<Vec<(TyValue, TyValue)>, EvalError> {
        let ctx: Vec<(&str, (TyValue, TyValue))> = ctx
            .iter()
            .map(|(name, (low, high))| (*name, ((*low).into(), (*high).into())))
            .collect();
        crate::ast::Node::try_from(expression)
            .unwrap()
            .eval_interval(&ctx)?
            .collect()
    }

    /// Returns the interval from `low` to `high`.
    fn interval(low: i32, high: i32) -> (TyValue, TyValue) {
        (low.into(), high.into())
    }

    #[test]
    fn even_power_of_interval_with_zero_starts_at_zero() {
        assert_eq!(
            intervals("pow(x, 2)", &[("x", (-1, 2))]),
            Ok(vec![interval(0, 4)])
        );
        assert_eq!(
            intervals("pow(x, 2)", &[("x", (-3, -2))]),
            Ok(vec![interval(4, 9)])
        );
        assert_eq!(
            intervals("pow(x, 4)", &[("x", (-2, 1))]),
            Ok(vec![interval(0, 16)])
        );
    }

    #[test]
    fn odd_and_negative_powers_of_intervals() {
        assert_eq!(
            intervals("pow(x, 3)", &[("x", (-2, 1))]),
            Ok(vec![interval(-8, 1)])
        );
        assert_eq!(
            intervals("pow(x, 0)", &[("x", (-2, 1))]),
            Ok(vec![interval(1, 1)])
        );
        assert_eq!(
            intervals("pow(x, -1)", &[("x", (2, 4))]),
            Ok(vec![(
                TyValue::try_from(0.25).unwrap(),
                TyValue::try_from(0.5).unwrap()
            )])
        );
        assert_eq!(
            intervals("pow(x, -1)", &[("x", (-1, 1))]),
            Err(EvalError::DivByZero)
        );
        assert_eq!(
            intervals("pow(x, y)", &[("x", (1, 2)), ("y", (1, 2))]),
            Err(EvalError::UnsupportedInterval)
        );
    }

    #[test]
    fn roots_of_intervals_are_exact() {
        assert_eq!(
            intervals("sqrt(x)", &[("x", (4, 9))]),
            Ok(vec![interval(2, 3)])
        );
        assert_eq!(
            intervals("root(x, 3)", &[("x", (-8, 27))]),
            Ok(vec![interval(-2, 3)])
        );
        assert_eq!(
            intervals("sqrt(x)", &[("x", (-1, 4))]),
            Err(EvalError::NoRealValue)
        );
    }

    #[test]
    fn comparisons_of_intervals() {
        let both = |e: &str| intervals(e, &[("x", (1, 2)), ("y", (2, 3))]);
        let t = Ok(vec![(true.into(), true.into())]);
        let f = Ok(vec![(false.into(), false.into())]);
        assert_eq!(both("x <= y"), t);
        assert_eq!(both("x > y"), f);
        assert_eq!(both("x < y"), Err(EvalError::IndeterminatePredicate));
        assert_eq!(both("x >= y"), Err(EvalError::IndeterminatePredicate));
        assert_eq!(both("x == y"), Err(EvalError::IndeterminatePredicate));
        assert_eq!(intervals("x < 3", &[("x", (1, 2))]), t);
        assert_eq!(intervals("x == 3", &[("x", (1, 2))]), f);
        assert_eq!(intervals("x == 3", &[("x", (3, 3))]), t);
        assert_eq!(intervals("x >= 3", &[("x", (3, 4))]), t);
    }

    #[test]
    fn plus_or_minus_of_intervals_gives_two_intervals() {
        assert_eq!(
            intervals("x ± 1", &[("x", (1, 2))]),
            Ok(vec![interval(2, 3), interval(0, 1)])
        );
    }

    #[test]
    fn interval_eval() {
        use crate::ast::Node;
        assert_eq!(
            Node::try_from("3.5 + 4.5")
                .unwrap()
                .eval_interval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(8.into(), 8.into())]),
        );
        assert_eq!(
            Node::try_from("min(3, 4)")
                .unwrap()
                .eval_interval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(3.into(), 3.into())]),
        );

        assert_eq!(
            Node::try_from("min(x, y)")
                .unwrap()
                .eval_interval(&vec![
                    ("x", (1.into(), 2.into())),
                    ("y", (5.into(), 6.into()))
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(1.into(), 2.into())]),
        );
        assert_eq!(
            Node::try_from("min(x, y)")
                .unwrap()
                .eval_interval(&vec![
                    ("x", (1.into(), 3.into())),
                    ("y", (2.into(), 4.into()))
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(1.into(), 3.into())]),
        );

        assert_eq!(
            Node::try_from("a / 2")
                .unwrap()
                .eval_interval(&vec![("a", (2.into(), 4.into())),])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(1.into(), 2.into())]),
        );

        assert_eq!(
            Node::try_from("a / b")
                .unwrap()
                .eval_interval(&vec![
                    ("a", (1.into(), 3.into())),
                    ("b", (2.into(), 4.into()))
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(
                TyValue::try_from(0.25).unwrap(),
                TyValue::try_from(1.5).unwrap()
            )]),
        );

        assert_eq!(
            Node::try_from("pow(a, 2)")
                .unwrap()
                .eval_interval(&vec![("a", (1.into(), 3.into())),])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(1.into(), 9.into())]),
        );
        assert_eq!(
            Node::try_from("sqrt(a)")
                .unwrap()
                .eval_interval(&vec![("a", (4.into(), 9.into())),])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(2.into(), 3.into())]),
        );

        assert_eq!(
            Node::try_from("a < b")
                .unwrap()
                .eval_interval(&vec![
                    ("a", (1.into(), 2.into())),
                    ("b", (3.into(), 4.into())),
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(true.into(), true.into())]),
        );
        assert_eq!(
            Node::try_from("a <= b")
                .unwrap()
                .eval_interval(&vec![
                    ("a", (4.into(), 5.into())),
                    ("b", (3.into(), 4.into())),
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            // `a <= b` is true for a = b = 4 and false for other values.
            Err(EvalError::IndeterminatePredicate),
        );
        assert_eq!(
            Node::try_from("a == b")
                .unwrap()
                .eval_interval(&vec![
                    ("a", (4.into(), 5.into())),
                    ("b", (3.into(), 4.into())),
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            // `a == b` is true for a = b = 4 and false for other values.
            Err(EvalError::IndeterminatePredicate),
        );
    }

    /// Returns the value of the constant expression.
    fn value(text: &str) -> Result<TyValue, EvalError> {
        Node::try_from(text).unwrap().finite_eval(&())
    }

    /// Returns the interval of the expression for `x` in the interval from
    /// the value of `min` to the value of `max`.
    fn rem_interval(expr: &str, min: &str, max: &str) -> Result<(TyValue, TyValue), EvalError> {
        let bounds = (value(min).unwrap(), value(max).unwrap());
        let intervals = Node::try_from(expr)
            .unwrap()
            .eval_interval(&vec![("x", bounds)])?
            .collect::<Result<Vec<_>, _>>()?;
        match intervals.as_slice() {
            [interval] => Ok(interval.clone()),
            other => panic!("the result is not one interval: {other:?}"),
        }
    }

    #[test]
    fn rem_is_the_remainder_of_the_floored_division() {
        assert_eq!(value("rem(7, 3)"), value("1"));
        assert_eq!(value("rem(6, 3)"), value("0"));
        assert_eq!(value("rem(7.5, 2)"), value("1.5"));
        assert_eq!(value("rem(1 / 3, 1 / 4)"), value("1 / 12"));
    }

    #[test]
    fn rem_is_zero_or_has_the_sign_of_the_divisor() {
        assert_eq!(value("rem(-1, 3)"), value("2"));
        assert_eq!(value("rem(-7.5, 2)"), value("0.5"));
        assert_eq!(value("rem(7, -3)"), value("-2"));
        assert_eq!(value("rem(-7, -3)"), value("-1"));
        assert_eq!(value("rem(-6, 3)"), value("0"));
    }

    #[test]
    fn rem_by_zero_is_a_division_by_zero() {
        assert_eq!(value("rem(1, 0)"), Err(EvalError::DivByZero));
        assert_eq!(value("rem(0, 0)"), Err(EvalError::DivByZero));
    }

    #[test]
    fn rem_does_not_accept_a_boolean() {
        assert_eq!(
            value("rem(true, 2)"),
            Err(EvalError::UnexpectedType(vec![Ty::Bool, Ty::Rational]))
        );
    }

    #[test]
    fn rem_prints_as_a_function_call() {
        ["rem(x, 3)", "2 * rem(x + 1, y)", "rem(rem(x, 4), 2)"]
            .into_iter()
            .for_each(|text| {
                let n = Node::try_from(text).unwrap();
                assert_eq!(n.to_string(), text);
            });
    }

    #[test]
    fn rem_interval_between_two_multiples_has_the_remainders_of_the_bounds() {
        let interval = |min: &str, max: &str| (value(min).unwrap(), value(max).unwrap());
        assert_eq!(rem_interval("rem(x, 3)", "7", "8"), Ok(interval("1", "2")));
        assert_eq!(
            rem_interval("rem(x, 3)", "0 - 2", "0 - 1"),
            Ok(interval("1", "2"))
        );
        assert_eq!(
            rem_interval("rem(x, -3)", "7", "8"),
            Ok(interval("0 - 2", "0 - 1"))
        );
    }

    #[test]
    fn rem_interval_with_a_multiple_is_from_zero_to_the_divisor() {
        let interval = |min: &str, max: &str| (value(min).unwrap(), value(max).unwrap());
        assert_eq!(rem_interval("rem(x, 3)", "2", "4"), Ok(interval("0", "3")));
        assert_eq!(
            rem_interval("rem(x, 3)", "0 - 10", "10"),
            Ok(interval("0", "3"))
        );
        assert_eq!(
            rem_interval("rem(x, -3)", "2", "4"),
            Ok(interval("0 - 3", "0"))
        );
    }

    #[test]
    fn rem_interval_needs_a_divisor_with_one_value() {
        assert_eq!(
            rem_interval("rem(5, x)", "2", "4"),
            Err(EvalError::UnsupportedInterval)
        );
        assert_eq!(
            rem_interval("rem(x, 0)", "2", "4"),
            Err(EvalError::DivByZero)
        );
    }
}

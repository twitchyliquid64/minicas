use crate::ast::{EvalContext, EvalContextInterval, EvalError, EvalIter, IntervalIter, Node};
use crate::{Ty, TyValue};
use num::BigRational;
use std::fmt;

/// A function of one `f64` value, such as `f64::sin`.
type RealFn = fn(f64) -> f64;

/// Returns the nearest `f64` value of `f` for the nearest `f64` value of
/// `value`, as a rational number.
///
/// # Errors
///
/// Returns [EvalError::Overflow] if `value` is too large for an `f64`.
fn approximate(value: &BigRational, f: RealFn) -> Result<BigRational, EvalError> {
    use num::ToPrimitive;
    value
        .to_f64()
        .filter(|x| x.is_finite())
        .map(f)
        .and_then(BigRational::from_float)
        .ok_or(EvalError::Overflow)
}

/// Returns bounds of a sine or a cosine on the interval from `min` to `max`.
///
/// `f` is the function. `peak` is an operand for which `f` has the value 1.
/// The function has the period 2π, and it has the value -1 at `peak + π`.
///
/// The bounds are the values of `f` at `min` and at `max`. A bound is 1 or
/// -1 instead if the interval contains an operand with that value. For an
/// interval with different bounds, the result is wider than the range of
/// `f` by the rounding error of the `f64` evaluation. For an interval with
/// equal bounds, the result is the value from [approximate].
///
/// # Errors
///
/// Returns [EvalError::Overflow] if the interval has equal bounds and the
/// bound is too large for an `f64`.
fn trig_interval(
    f: RealFn,
    peak: f64,
    min: &BigRational,
    max: &BigRational,
) -> Result<(BigRational, BigRational), EvalError> {
    use num::{One, ToPrimitive};
    use std::f64::consts::{PI, TAU};

    if min == max {
        return approximate(min, f).map(|value| (value.clone(), value));
    }
    let bound = |x: &BigRational| x.to_f64().filter(|x| x.is_finite());
    let Some((low, high)) = bound(min).zip(bound(max)) else {
        // A bound is too large for an `f64`. The range of the function is
        // a correct result for each interval.
        return Ok((-BigRational::one(), BigRational::one()));
    };
    let magnitude = low.abs().max(high.abs()) + 1.0;
    // The test for an extremum in the interval has a tolerance that is much
    // larger than its rounding error. An extremum that is only near the
    // interval makes the result wider, and the result stays correct.
    let tolerance = magnitude * 1e-12;
    let contains = |position: f64| {
        ((high + tolerance - position) / TAU).floor() >= ((low - tolerance - position) / TAU).ceil()
    };
    // The conversion of a bound to an `f64` has a relative error of at most
    // half of `f64::EPSILON`, and the slope of the function is at most 1.
    // The evaluation of the function has an error of about `f64::EPSILON`.
    let margin = magnitude * 4.0 * f64::EPSILON;
    let (at_low, at_high) = (f(low), f(high));
    let lower = if contains(peak + PI) {
        -1.0
    } else {
        (at_low.min(at_high) - margin).max(-1.0)
    };
    let upper = if contains(peak) {
        1.0
    } else {
        (at_low.max(at_high) + margin).min(1.0)
    };
    let rational =
        |x: f64| BigRational::from_float(x).expect("a bound from -1 to 1 is a finite number");
    Ok((rational(lower), rational(upper)))
}

/// UnaryOp enumerates the types of unary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Negate,
    Abs,
    /// The sine of an operand in radians. The value is the nearest `f64`
    /// value, so it is not exact.
    Sin,
    /// The cosine of an operand in radians. The value is the nearest `f64`
    /// value, so it is not exact.
    Cos,
}

impl UnaryOp {
    /// Returns true if the given type is valid as an operand for this operation.
    pub(crate) fn descendant_compatible(&self, ty: Option<Ty>) -> bool {
        use Ty::*;
        use UnaryOp::*;
        match (self, ty) {
            (Negate, Some(Bool) | Some(Rational) | None) => true,
            (Abs | Sin | Cos, Some(Rational) | None) => true,
            (Abs | Sin | Cos, Some(Bool)) => false,
            // No unary operator accepts a variant of an enumeration.
            (Negate | Abs | Sin | Cos, Some(Enum(_))) => false,
        }
    }
}

impl fmt::Display for UnaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use UnaryOp::*;
        match self {
            Negate => write!(f, "-"),
            Abs => write!(f, "abs"),
            Sin => write!(f, "sin"),
            Cos => write!(f, "cos"),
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
    /// Returns the sine of the operand. The operand is in radians.
    ///
    /// ```
    /// # use minicas_core::ast::{Node, Unary};
    /// let n: Node = Unary::sin(Node::var("x")).into();
    /// assert_eq!(n, "sin(x)".parse().unwrap());
    /// ```
    pub fn sin<V: Into<Node>>(operand: V) -> Self {
        Self::new(UnaryOp::Sin, operand)
    }
    /// Returns the cosine of the operand. The operand is in radians.
    ///
    /// ```
    /// # use minicas_core::ast::{Node, Unary};
    /// let n: Node = Unary::cos(Node::var("x")).into();
    /// assert_eq!(n, "cos(x)".parse().unwrap());
    /// ```
    pub fn cos<V: Into<Node>>(operand: V) -> Self {
        Self::new(UnaryOp::Cos, operand)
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
    ///
    /// # Errors
    ///
    /// Returns [EvalError::UnexpectedType] if the operation does not accept
    /// the type of the value. Returns [EvalError::Overflow] if the operand
    /// of a sine or a cosine is too large for an `f64`.
    pub(crate) fn eval_op(op: UnaryOp, v: TyValue) -> Result<TyValue, EvalError> {
        use num::Signed;
        match (op, v) {
            (UnaryOp::Negate, TyValue::Rational(r)) => Ok(TyValue::Rational(-r)),
            (UnaryOp::Negate, TyValue::Bool(b)) => Ok(TyValue::Bool(!b)),
            (UnaryOp::Abs, TyValue::Rational(r)) => Ok(TyValue::Rational(r.abs())),
            (UnaryOp::Sin, TyValue::Rational(r)) => {
                approximate(&r, f64::sin).map(TyValue::Rational)
            }
            (UnaryOp::Cos, TyValue::Rational(r)) => {
                approximate(&r, f64::cos).map(TyValue::Rational)
            }
            (UnaryOp::Abs | UnaryOp::Sin | UnaryOp::Cos, TyValue::Bool(_)) => {
                Err(EvalError::UnexpectedType(vec![Ty::Bool]))
            }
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
        let op = self.op;
        let iter = self.val.eval(ctx)?;
        Ok(Box::new(
            iter.map(move |v| v.and_then(|v| Self::eval_op(op, v))),
        ))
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
                Sin | Cos => match (min, max) {
                    (TyValue::Rational(min), TyValue::Rational(max)) => {
                        // The sine has the value 1 at π/2. The cosine has
                        // the value 1 at 0.
                        let (f, peak): (RealFn, f64) = match self.op {
                            Sin => (f64::sin, std::f64::consts::FRAC_PI_2),
                            _ => (f64::cos, 0.0),
                        };
                        trig_interval(f, peak, &min, &max)
                            .map(|(min, max)| (TyValue::Rational(min), TyValue::Rational(max)))
                    }
                    (min, max) => Err(EvalError::UnexpectedType(vec![min.ty(), max.ty()])),
                },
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
            UnaryOp::Abs | UnaryOp::Sin | UnaryOp::Cos => ATOM,
        }
    }

    /// Returns the expression as text. The text has parentheses if the
    /// binding power of the node is less than `min_power`.
    pub(crate) fn pretty_str(&self, min_power: Option<usize>) -> String {
        let power = self.binding_power();
        let text = match self.op {
            UnaryOp::Negate => format!("{}{}", self.op, self.val.pretty_str(Some(power))),
            UnaryOp::Abs => format!("|{}|", self.val.pretty_str(None)),
            UnaryOp::Sin | UnaryOp::Cos => format!("{}({})", self.op, self.val.pretty_str(None)),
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

    /// Returns the rational number `n / 100`.
    fn hundredths(n: i32) -> TyValue {
        use num::{BigInt, BigRational};
        TyValue::Rational(BigRational::new(BigInt::from(n), BigInt::from(100)))
    }

    /// Returns the interval of the expression for `x` in the interval from
    /// `min` to `max`, as `f64` values.
    fn interval_of(expr: &str, min: TyValue, max: TyValue) -> (f64, f64) {
        use crate::ast::Node;
        use num::ToPrimitive;

        let bounds = Node::try_from(expr)
            .unwrap()
            .eval_interval(&vec![("x", (min, max))])
            .unwrap()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        match bounds.as_slice() {
            [(TyValue::Rational(low), TyValue::Rational(high))] => {
                (low.to_f64().unwrap(), high.to_f64().unwrap())
            }
            other => panic!("the result is not one rational interval: {other:?}"),
        }
    }

    #[test]
    fn sin_and_cos_of_zero_are_exact() {
        assert_eq!(
            Unary::sin(TyValue::from(0)).finite_eval(&()),
            Ok(TyValue::from(0))
        );
        assert_eq!(
            Unary::cos(TyValue::from(0)).finite_eval(&()),
            Ok(TyValue::from(1))
        );
    }

    #[test]
    fn sin_and_cos_are_the_nearest_f64_values() {
        use num::BigRational;
        assert_eq!(
            Unary::sin(TyValue::from(2)).finite_eval(&()),
            Ok(TyValue::Rational(
                BigRational::from_float(2f64.sin()).unwrap()
            ))
        );
        assert_eq!(
            Unary::cos(TyValue::from(-3)).finite_eval(&()),
            Ok(TyValue::Rational(
                BigRational::from_float((-3f64).cos()).unwrap()
            ))
        );
    }

    #[test]
    fn sin_and_cos_do_not_accept_a_boolean() {
        let error = Err(EvalError::UnexpectedType(vec![Ty::Bool]));
        assert_eq!(Unary::sin(TyValue::Bool(true)).finite_eval(&()), error);
        assert_eq!(Unary::cos(TyValue::Bool(true)).finite_eval(&()), error);
    }

    #[test]
    fn sin_of_a_value_too_large_for_f64_is_an_overflow() {
        use crate::ast::Node;
        assert_eq!(
            Node::try_from("sin(pow(10, 400))")
                .unwrap()
                .finite_eval(&()),
            Err(EvalError::Overflow)
        );
    }

    #[test]
    fn sin_and_cos_print_as_function_calls() {
        use crate::ast::Node;
        ["sin(x)", "cos(x + 1)", "2 * sin(-x)", "-cos(sin(x))"]
            .into_iter()
            .for_each(|text| {
                let n = Node::try_from(text).unwrap();
                assert_eq!(n.to_string(), text);
                assert_eq!(Node::try_from(n.to_string().as_str()).unwrap(), n);
            });
    }

    #[test]
    fn interval_of_a_monotonic_part_has_the_values_at_the_bounds() {
        let (low, high) = interval_of("sin(x)", (-1).into(), 1.into());
        assert!(low <= (-1f64).sin() && (low - (-1f64).sin()).abs() < 1e-12);
        assert!(high >= 1f64.sin() && (high - 1f64.sin()).abs() < 1e-12);

        // The cosine decreases from 1 to 3.
        let (low, high) = interval_of("cos(x)", 1.into(), 3.into());
        assert!(low <= 3f64.cos() && (low - 3f64.cos()).abs() < 1e-12);
        assert!(high >= 1f64.cos() && (high - 1f64.cos()).abs() < 1e-12);
    }

    #[test]
    fn interval_that_contains_an_extremum_has_the_bound_of_the_extremum() {
        // The sine has a maximum at π/2 and a minimum at 3π/2.
        let (low, high) = interval_of("sin(x)", 1.into(), 2.into());
        assert_eq!(high, 1.0);
        assert!(low <= 1f64.sin() && (low - 1f64.sin()).abs() < 1e-12);
        let (low, high) = interval_of("sin(x)", 4.into(), 5.into());
        assert_eq!(low, -1.0);
        assert!(high >= 4f64.sin() && (high - 4f64.sin()).abs() < 1e-12);

        // The cosine has a maximum at 0 and a minimum at π.
        let (low, high) = interval_of("cos(x)", (-1).into(), 2.into());
        assert_eq!(high, 1.0);
        assert!(low <= 2f64.cos() && (low - 2f64.cos()).abs() < 1e-12);
        let (low, _) = interval_of("cos(x)", 3.into(), 4.into());
        assert_eq!(low, -1.0);
    }

    #[test]
    fn interval_longer_than_a_period_is_the_range() {
        use crate::ast::Node;
        assert_eq!(interval_of("sin(x)", 0.into(), 7.into()), (-1.0, 1.0));
        assert_eq!(
            interval_of("cos(x)", (-100).into(), 100.into()),
            (-1.0, 1.0)
        );
        // The upper bound is too large for an `f64`.
        let large = Node::try_from("pow(10, 400)")
            .unwrap()
            .finite_eval(&())
            .unwrap();
        assert_eq!(interval_of("sin(x)", 0.into(), large), (-1.0, 1.0));
    }

    #[test]
    fn interval_with_equal_bounds_is_the_value() {
        assert_eq!(interval_of("sin(x)", 0.into(), 0.into()), (0.0, 0.0));
        assert_eq!(
            interval_of("cos(x)", 2.into(), 2.into()),
            (2f64.cos(), 2f64.cos())
        );
    }

    #[test]
    fn interval_contains_the_values_at_points_of_the_interval() {
        // The intervals have different positions and lengths.
        let intervals = (0..40).map(|i| (37 * i - 700, 37 * i - 700 + 10 + 45 * (i % 7)));
        let functions: [(&str, RealFn); 2] = [("sin(x)", f64::sin), ("cos(x)", f64::cos)];
        intervals
            .flat_map(|interval| functions.iter().map(move |function| (interval, function)))
            .for_each(|((min, max), (expr, f))| {
                let (low, high) = interval_of(expr, hundredths(min), hundredths(max));
                let (start, end) = (f64::from(min) / 100.0, f64::from(max) / 100.0);
                (0..=100)
                    .map(|step| f(start + (end - start) * f64::from(step) / 100.0))
                    .for_each(|y| assert!(low <= y && y <= high, "{expr} in [{start}, {end}]"));
            });
    }
}

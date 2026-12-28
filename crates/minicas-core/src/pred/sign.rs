//! Sign analysis of an expression with variables.
//!
//! The analysis finds the signs that the values of an expression can have,
//! for each value of its variables. It uses only the structure of the
//! expression: an absolute value is not negative, and an even power is not
//! negative. A point where the expression has no value gives no sign. An
//! expression with no value at each point, such as `1 / 0`, has no sign, and
//! the analysis proves nothing about it.

use crate::TyValue;
use crate::ast::{BinaryOp, Node, UnaryOp};
use crate::pred::ValueClass;
use num::{BigInt, Integer, Signed, Zero};

/// The signs that the values of an expression can have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Signs {
    /// The expression can have a value less than zero.
    negative: bool,
    /// The expression can have the value zero.
    zero: bool,
    /// The expression can have a value greater than zero.
    positive: bool,
}

impl Signs {
    /// Each sign is possible. This is the result for an expression that the
    /// analysis has no information about.
    const ANY: Self = Self {
        negative: true,
        zero: true,
        positive: true,
    };

    /// No sign is possible: the expression has no value.
    const NONE: Self = Self {
        negative: false,
        zero: false,
        positive: false,
    };

    /// Returns true if no sign is possible.
    fn is_none(self) -> bool {
        self == Self::NONE
    }

    /// Only values greater than zero are possible.
    const POSITIVE: Self = Self {
        negative: false,
        zero: false,
        positive: true,
    };

    /// Returns the signs of a number.
    fn of_number(r: &num::BigRational) -> Self {
        Self {
            negative: r.is_negative(),
            zero: r.is_zero(),
            positive: r.is_positive(),
        }
    }

    /// Returns the signs of the negation.
    fn negate(self) -> Self {
        Self {
            negative: self.positive,
            zero: self.zero,
            positive: self.negative,
        }
    }

    /// Returns the signs of the absolute value.
    fn abs(self) -> Self {
        Self {
            negative: false,
            zero: self.zero,
            positive: self.negative || self.positive,
        }
    }

    /// Returns the signs of an expression that has the values of `self` or
    /// the values of `other`.
    fn union(self, other: Self) -> Self {
        Self {
            negative: self.negative || other.negative,
            zero: self.zero || other.zero,
            positive: self.positive || other.positive,
        }
    }

    /// Returns the signs of the sum.
    fn add(self, other: Self) -> Self {
        Self {
            negative: self.negative || other.negative,
            zero: (self.zero && other.zero)
                || (self.positive && other.negative)
                || (self.negative && other.positive),
            positive: self.positive || other.positive,
        }
    }

    /// Returns the signs of the product.
    fn mul(self, other: Self) -> Self {
        Self {
            negative: (self.positive && other.negative) || (self.negative && other.positive),
            zero: self.zero || other.zero,
            positive: (self.positive && other.positive) || (self.negative && other.negative),
        }
    }

    /// Returns the signs of the reciprocal. The reciprocal of zero has no
    /// value.
    fn recip(self) -> Self {
        Self {
            zero: false,
            ..self
        }
    }

    /// Returns the signs of the minimum.
    fn min(self, other: Self) -> Self {
        Self {
            negative: self.negative || other.negative,
            zero: (self.zero && (other.zero || other.positive))
                || (other.zero && (self.zero || self.positive)),
            positive: self.positive && other.positive,
        }
    }

    /// Returns the signs of the maximum.
    fn max(self, other: Self) -> Self {
        self.negate().min(other.negate()).negate()
    }

    /// Returns the signs of the power with the integer exponent.
    fn pow(self, exponent: &BigInt) -> Self {
        let power = match (exponent.is_zero(), exponent.is_even()) {
            (true, _) => Self::POSITIVE,
            (false, true) => self.abs(),
            (false, false) => self,
        };
        if exponent.is_negative() {
            power.recip()
        } else {
            power
        }
    }

    /// Returns the signs of the root with the integer index. An even root of
    /// a negative number has no value. A root with the index zero has no
    /// value.
    fn root(self, index: &BigInt) -> Self {
        let root = if index.is_even() {
            Self {
                negative: false,
                ..self
            }
        } else {
            self
        };
        if index.is_negative() {
            root.recip()
        } else {
            root
        }
    }

    /// Returns true if the expression has a value and each possible value is
    /// in the class. The analysis gives no information about the classes of
    /// integers.
    pub(crate) fn proves(self, class: ValueClass) -> bool {
        if self.is_none() {
            return false;
        }
        match class {
            ValueClass::Positive => !self.negative && !self.zero,
            ValueClass::Negative => !self.positive && !self.zero,
            ValueClass::NonNegative => !self.negative,
            ValueClass::NonZero => !self.zero,
            ValueClass::Integer
            | ValueClass::Even
            | ValueClass::Odd
            | ValueClass::Number
            | ValueClass::True => false,
        }
    }
}

/// Returns the value of a constant expression, if it is an integer.
fn constant_integer(n: &Node) -> Option<BigInt> {
    match n.finite_eval(&()) {
        Ok(TyValue::Rational(r)) if r.is_integer() => Some(r.to_integer()),
        _ => None,
    }
}

/// Returns the signs that the values of the expression can have. A boolean
/// expression and a variant of an enumeration have no sign, so the result is
/// [Signs::ANY].
pub(crate) fn signs(n: &Node) -> Signs {
    match n {
        Node::Const(c) => match c.value() {
            TyValue::Rational(r) => Signs::of_number(r),
            TyValue::Bool(_) | TyValue::Variant(_) => Signs::ANY,
        },
        Node::Var(_) => Signs::ANY,
        Node::Unary(u) => match u.op {
            UnaryOp::Negate => signs(u.operand()).negate(),
            UnaryOp::Abs => signs(u.operand()).abs(),
            // A sine or a cosine of an operand with no value has no value.
            // Otherwise the analysis has no information about its sign.
            UnaryOp::Sin | UnaryOp::Cos if signs(u.operand()).is_none() => Signs::NONE,
            UnaryOp::Sin | UnaryOp::Cos => Signs::ANY,
        },
        Node::Binary(b) => {
            let (l, r) = (signs(b.lhs()), signs(b.rhs()));
            // An operation has no value if an operand has no value.
            if l.is_none() || (r.is_none() && !matches!(b.op, BinaryOp::Cmp(_))) {
                return Signs::NONE;
            }
            match b.op {
                BinaryOp::Add => l.add(r),
                BinaryOp::Sub => l.add(r.negate()),
                BinaryOp::PlusOrMinus => l.add(r).union(l.add(r.negate())),
                BinaryOp::Mul => l.mul(r),
                // A division by an expression that is always zero has no
                // value.
                BinaryOp::Div if r.recip().is_none() => Signs::NONE,
                BinaryOp::Div => l.mul(r.recip()),
                BinaryOp::Min => l.min(r),
                // A remainder of a division by an expression that is always
                // zero has no value.
                BinaryOp::Rem if r.recip().is_none() => Signs::NONE,
                // A remainder is zero or has the sign of the divisor.
                BinaryOp::Rem => Signs {
                    negative: r.negative,
                    zero: true,
                    positive: r.positive,
                },
                BinaryOp::Max => l.max(r),
                // A power or a root with an exponent that is not a constant
                // integer has a known sign only if the operand is not
                // negative. The result is then not negative.
                BinaryOp::Pow => match constant_integer(b.rhs()) {
                    Some(exponent) => l.pow(&exponent),
                    None if !l.negative => Signs {
                        negative: false,
                        zero: l.zero,
                        positive: true,
                    },
                    None => Signs::ANY,
                },
                BinaryOp::Root => match constant_integer(b.rhs()) {
                    Some(index) => l.root(&index),
                    None if !l.negative => Signs {
                        negative: false,
                        zero: l.zero,
                        positive: true,
                    },
                    None => Signs::ANY,
                },
                BinaryOp::Cmp(_) => Signs::ANY,
            }
        }
        Node::Piecewise(p) => p
            .iter_branches()
            .map(|(body, _)| signs(body))
            .fold(signs(p.else_branch()), Signs::union),
        Node::Embed(e) => e
            .entries
            .iter()
            .map(signs)
            .reduce(Signs::union)
            .expect("an embedding has at least one entry"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proves(s: &str, class: ValueClass) -> bool {
        signs(&Node::try_from(s).unwrap()).proves(class)
    }

    #[test]
    fn variable_has_each_sign() {
        assert!(!proves("x", ValueClass::NonNegative));
        assert!(!proves("x", ValueClass::NonZero));
    }

    #[test]
    fn absolute_value_and_even_power_are_not_negative() {
        assert!(proves("|x|", ValueClass::NonNegative));
        assert!(proves("pow(x, 2)", ValueClass::NonNegative));
        assert!(proves("sqrt(x)", ValueClass::NonNegative));
        assert!(!proves("pow(x, 3)", ValueClass::NonNegative));
        assert!(!proves("root(x, 3)", ValueClass::NonNegative));
        assert!(!proves("|x|", ValueClass::Positive));
    }

    #[test]
    fn sums_and_products_combine_the_signs() {
        assert!(proves("|x| + pow(y, 2)", ValueClass::NonNegative));
        assert!(proves("|x| + 1", ValueClass::Positive));
        assert!(proves("|x| * |y|", ValueClass::NonNegative));
        assert!(proves("-|x| - 1", ValueClass::Negative));
        assert!(proves("(|x| + 1) / (|y| + 2)", ValueClass::Positive));
        assert!(!proves("|x| - |y|", ValueClass::NonNegative));
        assert!(!proves("|x| * y", ValueClass::NonNegative));
    }

    #[test]
    fn sine_and_cosine_have_each_sign() {
        assert!(!proves("sin(x)", ValueClass::NonNegative));
        assert!(!proves("cos(x)", ValueClass::NonZero));
        assert!(!proves("sin(|x| + 1)", ValueClass::Positive));
        // The operand has no value, so the sine has no value.
        assert!(!proves("|sin(1 / 0)|", ValueClass::NonNegative));
    }

    #[test]
    fn remainder_is_zero_or_has_the_sign_of_the_divisor() {
        assert!(proves("rem(x, 3)", ValueClass::NonNegative));
        assert!(proves("rem(x, |y| + 1)", ValueClass::NonNegative));
        assert!(proves("rem(x, 3) + 1", ValueClass::Positive));
        assert!(!proves("rem(x, 3)", ValueClass::Positive));
        assert!(!proves("rem(x, -3)", ValueClass::NonNegative));
        assert!(proves("-rem(x, -3)", ValueClass::NonNegative));
        assert!(!proves("rem(x, y)", ValueClass::NonNegative));
        // The divisor is zero, so the remainder has no value.
        assert!(!proves("rem(x, 0)", ValueClass::NonNegative));
    }

    #[test]
    fn minimum_and_maximum() {
        assert!(proves("max(x, 1)", ValueClass::Positive));
        assert!(proves("max(|x|, y)", ValueClass::NonNegative));
        assert!(proves("min(|x|, |y|)", ValueClass::NonNegative));
        assert!(!proves("min(|x|, y)", ValueClass::NonNegative));
        assert!(proves("min(x, -1)", ValueClass::Negative));
    }

    #[test]
    fn powers_with_negative_exponents_are_not_zero() {
        assert!(proves("pow(x, -2)", ValueClass::Positive));
        assert!(proves("pow(x, -1)", ValueClass::NonZero));
        assert!(proves("pow(x, 0)", ValueClass::Positive));
    }

    #[test]
    fn plus_or_minus_has_the_signs_of_the_sum_and_the_difference() {
        assert!(!proves("2 ± 1", ValueClass::Positive));
        assert!(proves("|x| ± 0", ValueClass::NonNegative));
    }

    #[test]
    fn piecewise_function_has_the_signs_of_each_body() {
        assert!(proves(
            "{|x| if y > 0; otherwise pow(x, 2)}",
            ValueClass::NonNegative
        ));
        assert!(!proves(
            "{|x| if y > 0; otherwise x}",
            ValueClass::NonNegative
        ));
    }

    #[test]
    fn expression_with_no_value_proves_nothing() {
        let classes = [
            ValueClass::Positive,
            ValueClass::Negative,
            ValueClass::NonNegative,
            ValueClass::NonZero,
        ];
        [
            "1 / 0",
            "x / 0",
            "|x| / 0",
            "1 / 0 + 1",
            "|1 / 0|",
            "sqrt(-1)",
            "sqrt(-|x| - 1)",
            "pow(0, -1)",
            "root(0, -2)",
            "max(1, 1 / 0)",
            "2 * (x / 0)",
            "{1 / 0 if x > 0; otherwise sqrt(-1)}",
        ]
        .into_iter()
        .for_each(|s| {
            classes
                .iter()
                .for_each(|c| assert!(!proves(s, *c), "`{s}` proves {c:?}"));
        });
    }

    #[test]
    fn division_can_not_give_zero_from_a_numerator_that_is_not_zero() {
        assert!(proves("1 / x", ValueClass::NonZero));
        assert!(proves("(|x| + 1) / y", ValueClass::NonZero));
        assert!(!proves("x / y", ValueClass::NonZero));
        assert!(proves("1 / |x|", ValueClass::Positive));
    }

    #[test]
    fn powers_and_roots_with_variable_exponents() {
        assert!(proves("pow(|x|, n)", ValueClass::NonNegative));
        assert!(proves("pow(|x| + 1, n)", ValueClass::Positive));
        assert!(!proves("pow(x, n)", ValueClass::NonNegative));
        assert!(proves("root(|x|, n)", ValueClass::NonNegative));
        assert!(!proves("root(x, n)", ValueClass::NonNegative));
    }

    #[test]
    fn roots_with_constant_indices() {
        assert!(proves("root(x, 4)", ValueClass::NonNegative));
        assert!(proves("root(x, -2)", ValueClass::Positive));
        assert!(proves("root(|x| + 1, 3)", ValueClass::Positive));
        assert!(proves("root(-|x| - 1, 3)", ValueClass::Negative));
        assert!(!proves("root(x, 3)", ValueClass::NonZero));
    }

    #[test]
    fn boolean_expressions_have_no_sign() {
        assert!(!proves("x < y", ValueClass::NonNegative));
        assert!(!proves("true", ValueClass::NonZero));
    }

    /// Returns true if the number is in the set of signs.
    fn allows(signs: Signs, r: &num::BigRational) -> bool {
        (r.is_negative() && signs.negative)
            || (r.is_zero() && signs.zero)
            || (r.is_positive() && signs.positive)
    }

    /// The analysis is sound if each value of an expression at each sample
    /// point has a sign that the analysis gives.
    #[test]
    fn each_value_of_random_expressions_has_a_possible_sign() {
        use crate::testing::{Operators, expressions, points, variables};
        let failures: Vec<String> = expressions(0x51e9, 6000, 4, Operators::All)
            .iter()
            .filter_map(|n| {
                let possible = signs(n);
                points(&variables([n])).into_iter().find_map(|point| {
                    // A point with an error for one value of `±` still has
                    // the other values.
                    let wrong =
                        n.eval(&point)
                            .ok()?
                            .filter_map(Result::ok)
                            .find_map(|v| match v {
                                TyValue::Rational(r) if !allows(possible, &r) => Some(r),
                                _ => None,
                            })?;
                    Some(format!(
                        "`{n}` has the value {wrong} at {point:?}: {possible:?}"
                    ))
                })
            })
            .collect();
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    /// The analysis must give information for a useful share of the
    /// expressions. This check finds an analysis that is sound only because
    /// it always answers with each sign.
    #[test]
    fn analysis_proves_a_class_for_many_random_expressions() {
        use crate::testing::{Operators, expressions};
        let all = expressions(0x51e9, 2000, 3, Operators::All);
        let proven = all
            .iter()
            .filter(|n| n.finite_eval(&()).is_err())
            .filter(|n| {
                let s = signs(n);
                s.proves(ValueClass::NonNegative)
                    || s.proves(ValueClass::Negative)
                    || s.proves(ValueClass::NonZero)
            })
            .count();
        assert!(
            proven > 100,
            "only {proven} expressions have a proven class"
        );
    }

    #[test]
    fn analysis_does_not_prove_integer_classes() {
        assert!(!proves("2", ValueClass::Integer));
        assert!(!proves("pow(x, 2)", ValueClass::Even));
    }
}

//! Collection of like terms in sums and of like factors in products.
//!
//! Addition and multiplication are associative and commutative, so the
//! terms of a sum can be in any order and any grouping. A rewrite rule
//! matches a fixed shape of two operands, so it cannot combine `x` and `x`
//! in `x + y + x`. This module flattens a sum or a product into a list of
//! operands, combines the operands that are alike, and builds the result
//! again.

use crate::TyValue;
use crate::ast::{AstNode, Binary, BinaryOp, NodeInner, Unary, UnaryOp};
use num::{BigInt, BigRational, One, Signed, Zero};

/// The sign of a term in a sum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sign {
    /// The sum adds the term.
    Plus,
    /// The sum subtracts the term.
    Minus,
}

impl Sign {
    /// Returns the other sign.
    fn flip(self) -> Self {
        match self {
            Self::Plus => Self::Minus,
            Self::Minus => Self::Plus,
        }
    }
}

/// The side of a quotient that a factor of a product is on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Side {
    /// The product multiplies by the factor.
    Numerator,
    /// The product divides by the factor.
    Denominator,
}

impl Side {
    /// Returns the other side.
    fn flip(self) -> Self {
        match self {
            Self::Numerator => Self::Denominator,
            Self::Denominator => Self::Numerator,
        }
    }
}

/// Returns the terms of a sum with their signs, in order. The sum is a tree
/// of additions, subtractions and negations. Each other node is a term.
///
/// ```
/// # use minicas_core::ast::{Node, Sign, sum_terms};
/// let n = Node::try_from("a - (b + -c)").unwrap();
/// let terms: Vec<(Sign, String)> = sum_terms(&n)
///     .into_iter()
///     .map(|(sign, term)| (sign, term.to_string()))
///     .collect();
/// assert_eq!(
///     terms,
///     vec![
///         (Sign::Plus, "a".to_string()),
///         (Sign::Minus, "b".to_string()),
///         (Sign::Plus, "c".to_string()),
///     ]
/// );
/// ```
pub fn sum_terms(n: &NodeInner) -> Vec<(Sign, &NodeInner)> {
    fn collect<'a>(n: &'a NodeInner, sign: Sign, out: &mut Vec<(Sign, &'a NodeInner)>) {
        match n {
            NodeInner::Binary(b) if b.op == BinaryOp::Add => {
                collect(b.lhs(), sign, out);
                collect(b.rhs(), sign, out);
            }
            NodeInner::Binary(b) if b.op == BinaryOp::Sub => {
                collect(b.lhs(), sign, out);
                collect(b.rhs(), sign.flip(), out);
            }
            NodeInner::Unary(u) if u.op == UnaryOp::Negate => {
                collect(u.operand(), sign.flip(), out)
            }
            _ => out.push((sign, n)),
        }
    }
    let mut out = Vec::new();
    collect(n, Sign::Plus, &mut out);
    out
}

/// Returns the factors of a product with their sides, in order. The product
/// is a tree of multiplications and divisions. Each other node is a factor.
///
/// ```
/// # use minicas_core::ast::{Node, Side, product_factors};
/// let n = Node::try_from("a * b / (c / d)").unwrap();
/// let factors: Vec<(Side, String)> = product_factors(&n)
///     .into_iter()
///     .map(|(side, factor)| (side, factor.to_string()))
///     .collect();
/// assert_eq!(
///     factors,
///     vec![
///         (Side::Numerator, "a".to_string()),
///         (Side::Numerator, "b".to_string()),
///         (Side::Denominator, "c".to_string()),
///         (Side::Numerator, "d".to_string()),
///     ]
/// );
/// ```
pub fn product_factors(n: &NodeInner) -> Vec<(Side, &NodeInner)> {
    fn collect<'a>(n: &'a NodeInner, side: Side, out: &mut Vec<(Side, &'a NodeInner)>) {
        match n {
            NodeInner::Binary(b) if b.op == BinaryOp::Mul => {
                collect(b.lhs(), side, out);
                collect(b.rhs(), side, out);
            }
            NodeInner::Binary(b) if b.op == BinaryOp::Div => {
                collect(b.lhs(), side, out);
                collect(b.rhs(), side.flip(), out);
            }
            _ => out.push((side, n)),
        }
    }
    let mut out = Vec::new();
    collect(n, Side::Numerator, &mut out);
    out
}

/// Combines the like terms of each sum and the like factors of each product
/// in the expression. Returns true if the expression changed.
///
/// In a sum, terms that differ only in a constant coefficient combine:
/// `3x + y - x` is `2x + y`. The order of the factors in a term is not
/// important, so `2 * x * y - y * x` is `x * y`. In a product, factors with
/// the same base combine, and their integer exponents add: `x * y *
/// pow(x, 2)` is `pow(x, 3) * y`. The constant coefficients of a product
/// reduce to a fraction in lowest terms: `(6x) / 4` is `(3 * x) / 2`.
///
/// A sum changes only if it has fewer terms after the combination. A product
/// changes only if it has fewer factors, or if its constant coefficients
/// change. A sum or a product with only constants does not change, because
/// that is constant folding. A term that contains `±` does not combine,
/// because each `±` chooses its sign independently. A product with a
/// division by the constant zero does not change.
///
/// ```
/// # use minicas_core::ast::{Node, collect_like_terms};
/// let mut n = Node::try_from("x + y + 2x - y").unwrap();
/// assert!(collect_like_terms(&mut n));
/// assert_eq!(n, Node::try_from("3x").unwrap());
///
/// let mut n = Node::try_from("x * y / x").unwrap();
/// assert!(collect_like_terms(&mut n));
/// assert_eq!(n, Node::try_from("y").unwrap());
///
/// let mut n = Node::try_from("x + y").unwrap();
/// assert!(!collect_like_terms(&mut n));
/// ```
pub fn collect_like_terms<N: AstNode>(n: &mut N) -> bool {
    n.get_mut(std::iter::empty())
        .map(|n| collect_recursive(n, None))
        .expect("an empty path refers to the node itself")
}

/// The kind of an associative and commutative expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A tree of additions, subtractions and negations.
    Sum,
    /// A tree of multiplications and divisions.
    Product,
}

/// Returns the kind of expression that the root node of `n` is part of.
fn kind(n: &NodeInner) -> Option<Kind> {
    match n {
        NodeInner::Binary(b) => match b.op {
            BinaryOp::Add | BinaryOp::Sub => Some(Kind::Sum),
            BinaryOp::Mul | BinaryOp::Div => Some(Kind::Product),
            _ => None,
        },
        NodeInner::Unary(u) if u.op == UnaryOp::Negate => Some(Kind::Sum),
        _ => None,
    }
}

/// Combines the like terms and factors in `n`. `parent` is the kind of the
/// parent node of `n`. Returns true if `n` changed.
fn collect_recursive(n: &mut NodeInner, parent: Option<Kind>) -> bool {
    let kind = kind(n);
    // Combine the subexpressions first. Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| collect_recursive(child, kind))
        .fold(false, |changed, child_changed| changed | child_changed);

    // Only the root node of a sum or a product combines its terms. A node
    // with a parent of the same kind is an inner node of the same sum or
    // product.
    // A result that is equal to `n` is not a change. For example, `1 / x`
    // becomes `1 / x` again.
    let combined = match kind {
        _ if kind == parent => None,
        Some(Kind::Sum) => combine_sum(n),
        Some(Kind::Product) => combine_product(n),
        None => None,
    }
    .filter(|combined| combined != n);
    let changed = combined.is_some();
    if let Some(combined) = combined {
        *n = combined;
    }
    children_changed || changed
}

/// Returns the rational value of a constant node or of a negated constant
/// node, or `None` if the node is neither.
fn rational(n: &NodeInner) -> Option<BigRational> {
    match n {
        NodeInner::Unary(u) if u.op == UnaryOp::Negate => rational(u.operand()).map(|r| -r),
        _ => match n.as_const().map(|c| c.value()) {
            Some(TyValue::Rational(r)) => Some(r.clone()),
            _ => None,
        },
    }
}

/// Returns a constant node with the value.
fn constant(value: BigRational) -> NodeInner {
    NodeInner::new_const(TyValue::Rational(value))
}

/// Returns true if the node is a boolean constant. A sum or a product with
/// a boolean operand has no numeric value, so it does not change.
fn is_bool(n: &NodeInner) -> bool {
    matches!(n.as_const().map(|c| c.value()), Some(TyValue::Bool(_)))
}

/// Returns true if the two lists of factors are equal when the order is not
/// important. A factor that contains `±` is not equal to any factor.
fn same_factors(a: &[(Side, &NodeInner)], b: &[(Side, &NodeInner)]) -> bool {
    let count = |list: &[(Side, &NodeInner)], factor: &(Side, &NodeInner)| {
        list.iter().filter(|f| *f == factor).count()
    };
    a.len() == b.len()
        && a.iter()
            .all(|f| !f.1.has_plus_or_minus() && count(a, f) == count(b, f))
}

/// Returns the product of a positive constant and integer powers of bases.
/// The bases with a negative exponent go in the denominator. The constant
/// coefficient is the first factor of the numerator and of the denominator.
/// With no bases, the product is the constant.
fn build_product(coefficient: &BigRational, powers: Vec<(NodeInner, BigInt)>) -> NodeInner {
    if powers.is_empty() {
        return constant(coefficient.clone());
    }
    let power = |base: NodeInner, exponent: BigInt| -> NodeInner {
        if exponent.is_one() {
            base
        } else {
            Binary::pow(base, constant(BigRational::from_integer(exponent))).into()
        }
    };
    let product = |coefficient: BigInt, factors: Vec<NodeInner>| -> Option<NodeInner> {
        (!coefficient.is_one())
            .then(|| constant(BigRational::from_integer(coefficient)))
            .into_iter()
            .chain(factors)
            .reduce(|acc, f| Binary::mul(acc, f).into())
    };
    let (positive, negative): (Vec<_>, Vec<_>) =
        powers.into_iter().partition(|(_, e)| e.is_positive());
    let numerator = product(
        coefficient.numer().clone(),
        positive.into_iter().map(|(b, e)| power(b, e)).collect(),
    )
    .unwrap_or_else(|| constant(BigRational::one()));
    match product(
        coefficient.denom().clone(),
        negative.into_iter().map(|(b, e)| power(b, -e)).collect(),
    ) {
        Some(denominator) => Binary::div(numerator, denominator).into(),
        None => numerator,
    }
}

/// A term of a sum: a constant coefficient times a product of factors.
struct Term<'a> {
    coefficient: BigRational,
    /// The non-constant factors. A constant term has no factors.
    factors: Vec<(Side, &'a NodeInner)>,
}

impl<'a> Term<'a> {
    /// Splits a term of a sum into a coefficient and the other factors.
    fn new(sign: Sign, term: &'a NodeInner) -> Self {
        let (constants, factors): (Vec<_>, Vec<_>) = product_factors(term)
            .into_iter()
            .partition(|(_, f)| rational(f).is_some());
        let coefficient = constants
            .iter()
            .filter_map(|(side, f)| rational(f).map(|c| (side, c)))
            .try_fold(BigRational::one(), |acc, (side, c)| match side {
                Side::Numerator => Some(acc * c),
                Side::Denominator => (!c.is_zero()).then(|| acc / c),
            });
        // A division by the constant zero makes the whole term one factor.
        let (coefficient, factors) = match coefficient {
            Some(c) => (c, factors),
            None => (BigRational::one(), vec![(Side::Numerator, term)]),
        };
        let coefficient = match sign {
            Sign::Plus => coefficient,
            Sign::Minus => -coefficient,
        };
        Self {
            coefficient,
            factors,
        }
    }
}

/// Returns the sum with its like terms combined, or `None` if the sum does
/// not change.
fn combine_sum(n: &NodeInner) -> Option<NodeInner> {
    let terms = sum_terms(n);
    if terms.iter().any(|(_, t)| is_bool(t)) || terms.iter().all(|(_, t)| rational(t).is_some()) {
        return None;
    }

    // Add the coefficients of the terms with the same factors.
    let groups = terms.iter().map(|(sign, t)| Term::new(*sign, t)).fold(
        Vec::<Term>::new(),
        |mut groups, term| {
            match groups
                .iter_mut()
                .find(|g| same_factors(&g.factors, &term.factors))
            {
                Some(group) => group.coefficient += term.coefficient,
                None => groups.push(term),
            }
            groups
        },
    );
    let groups: Vec<Term> = groups
        .into_iter()
        .filter(|g| !g.coefficient.is_zero())
        .collect();
    if groups.len().max(1) >= terms.len() {
        return None;
    }

    // Build the sum again. The positive terms are first, then the negative
    // terms. The constant term is last, as the rules expect.
    let (constant_terms, other_terms): (Vec<_>, Vec<_>) =
        groups.into_iter().partition(|g| g.factors.is_empty());
    let (positive, negative): (Vec<_>, Vec<_>) = other_terms
        .into_iter()
        .partition(|g| g.coefficient.is_positive());
    let signed_terms = positive
        .into_iter()
        .chain(negative)
        .chain(constant_terms)
        .map(|g| {
            let powers = g
                .factors
                .into_iter()
                .map(|(side, f)| {
                    let exponent = match side {
                        Side::Numerator => BigInt::one(),
                        Side::Denominator => -BigInt::one(),
                    };
                    (f.clone(), exponent)
                })
                .collect();
            (
                g.coefficient.is_negative(),
                build_product(&g.coefficient.abs(), powers),
            )
        });
    Some(
        signed_terms
            .fold(None, |sum: Option<NodeInner>, (negative, t)| {
                Some(match (sum, negative) {
                    (None, false) => t,
                    (None, true) => Unary::negate(t).into(),
                    (Some(s), false) => Binary::add(s, t).into(),
                    (Some(s), true) => Binary::sub(s, t).into(),
                })
            })
            .unwrap_or_else(|| constant(BigRational::zero())),
    )
}

/// Returns the product with its like factors combined, or `None` if the
/// product does not change.
fn combine_product(n: &NodeInner) -> Option<NodeInner> {
    let factors = product_factors(n);
    if factors.iter().any(|(_, f)| is_bool(f)) || factors.iter().all(|(_, f)| rational(f).is_some())
    {
        return None;
    }

    // The constant factors multiply into one coefficient. A division by the
    // constant zero has no value, so the product does not change.
    let constants: Vec<(Side, BigRational)> = factors
        .iter()
        .filter_map(|(side, f)| rational(f).map(|c| (*side, c)))
        .collect();
    let coefficient =
        constants
            .iter()
            .try_fold(BigRational::one(), |acc, (side, c)| match side {
                Side::Numerator => Some(acc * c),
                Side::Denominator => (!c.is_zero()).then(|| acc / c),
            })?;
    if coefficient.is_zero() {
        return Some(constant(BigRational::zero()));
    }

    // Each other factor is a base raised to an integer exponent. Add the
    // exponents of the factors with the same base.
    let powers = factors
        .iter()
        .filter(|(_, f)| rational(f).is_none())
        .map(|(side, factor)| {
            let integer_power = factor.as_binary().and_then(|b| match rational(b.rhs()) {
                Some(e) if b.op == BinaryOp::Pow && e.is_integer() => {
                    Some((b.lhs().as_inner(), e.to_integer()))
                }
                _ => None,
            });
            let (base, exponent) = integer_power.unwrap_or((*factor, BigInt::one()));
            match side {
                Side::Numerator => (base, exponent),
                Side::Denominator => (base, -exponent),
            }
        })
        .fold(
            Vec::<(&NodeInner, BigInt)>::new(),
            |mut groups, (base, exponent)| {
                match groups
                    .iter_mut()
                    .find(|(b, _)| *b == base && !base.has_plus_or_minus())
                {
                    Some((_, e)) => *e += exponent,
                    None => groups.push((base, exponent)),
                }
                groups
            },
        );
    let powers: Vec<(NodeInner, BigInt)> = powers
        .into_iter()
        .filter(|(_, e)| !e.is_zero())
        .map(|(b, e)| (b.clone(), e))
        .collect();

    // The product changes if it has fewer factors, or if its constants
    // change. For example, `(2x) / 4` becomes `x / 2`.
    let magnitude = coefficient.abs();
    let new_constants: Vec<(Side, BigRational)> = [
        (Side::Numerator, magnitude.numer()),
        (Side::Denominator, magnitude.denom()),
    ]
    .into_iter()
    .filter(|(_, c)| !c.is_one())
    .map(|(side, c)| (side, BigRational::from_integer(c.clone())))
    .collect();
    let old_constants: Vec<(Side, BigRational)> = constants
        .into_iter()
        .map(|(side, c)| (side, c.abs()))
        .collect();
    let count = (powers.len() + new_constants.len()).max(1);
    if count > factors.len() || (count == factors.len() && old_constants == new_constants) {
        return None;
    }

    let product = build_product(&magnitude, powers);
    Some(if coefficient.is_negative() {
        Unary::negate(product).into()
    } else {
        product
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Node;

    /// Checks that [collect_like_terms] changes `from` to `to`.
    #[track_caller]
    fn collects(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        assert!(collect_like_terms(&mut n), "`{from}` did not change");
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    /// Checks that [collect_like_terms] does not change `s`.
    #[track_caller]
    fn unchanged(s: &str) {
        let mut n = Node::try_from(s).unwrap();
        assert!(!collect_like_terms(&mut n), "`{s}` became `{n}`");
    }

    #[test]
    fn like_terms_that_are_not_adjacent_combine() {
        collects("x + y + x", "2x + y");
        collects("x + y - x", "y");
        collects("3x + y - x", "2x + y");
        collects("x + 2 + y + 3", "x + y + 5");
        collects("a + b + c - b - a", "c");
        collects("2 * x * y + z - x * y", "x * y + z");
        collects("y * x * 3 - x * y", "2 * y * x");
    }

    #[test]
    fn negative_results_use_subtraction() {
        collects("x - 3x + y", "y - 2x");
        collects("y - x - x", "y - 2x");
        collects("x + 1 - 4 - x * 0 + y", "x + y - 3");
        collects("-x - x", "-(2x)");
    }

    #[test]
    fn sum_of_terms_that_cancel_is_zero() {
        collects("x - y - x + y", "0");
    }

    #[test]
    fn sum_without_like_terms_does_not_change() {
        unchanged("x + y");
        unchanged("x - y + 2");
        unchanged("2x + 3y");
        unchanged("-(x + 3)");
    }

    #[test]
    fn constants_alone_are_not_folded() {
        unchanged("1 + 2 + 3");
        unchanged("2 * 3 / 4");
    }

    #[test]
    fn terms_with_plus_or_minus_do_not_combine() {
        unchanged("(x ± 1) + y + (x ± 1)");
        unchanged("(x ± 1) * y * (x ± 1)");
    }

    #[test]
    fn like_factors_that_are_not_adjacent_combine() {
        collects("x * y * x", "pow(x, 2) * y");
        collects("x * y / x", "y");
        collects("x * y * pow(x, 2)", "pow(x, 3) * y");
        collects("2x * y * 3x", "6 * pow(x, 2) * y");
        collects("x / (y * pow(x, 3))", "1 / (pow(x, 2) * y)");
        collects("(x + 1) * y * (x + 1)", "pow(x + 1, 2) * y");
    }

    #[test]
    fn constant_coefficients_reduce() {
        collects("(6x) / 3", "2x");
        collects("(2x) / 4", "x / 2");
        collects("(6x) / 4", "(3 * x) / 2");
        collects("2 * (3 * x)", "6x");
        collects("x * 0 * y", "0");
        unchanged("(2x) / 3");
        unchanged("2 * (x / y)");
    }

    #[test]
    fn constant_results_are_constants() {
        collects("x + 0.5 + 1", "x + 1.5");
        collects("(3x) / (2x)", "1.5");
        collects("x - 0.5 - 1", "x - 1.5");
    }

    #[test]
    fn fractional_coefficients_add() {
        collects("x / 2 + x / 2", "x");
        collects("x + x / 2", "(3 * x) / 2");
        collects("x / 2 - x", "-(x / 2)");
    }

    #[test]
    fn reciprocal_does_not_change() {
        unchanged("1 / x");
        unchanged("1 / (x * y)");
    }

    #[test]
    fn division_by_constant_zero_does_not_change() {
        unchanged("x / 0 * x");
    }

    #[test]
    fn piecewise_branches_combine() {
        collects(
            "{x + x if y * y > 0; otherwise z - z}",
            "{2x if pow(y, 2) > 0; otherwise 0}",
        );
    }

    #[test]
    fn inner_sums_and_products_combine() {
        collects("pow(x + x, 2)", "pow(2x, 2)");
        collects("(x * x) + y + (x * x)", "2 * pow(x, 2) + y");
    }
}

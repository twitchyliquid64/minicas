//! Collection of like terms in sums and of like factors in products.
//!
//! Addition and multiplication are associative and commutative, so the
//! terms of a sum can be in any order and any grouping. A rewrite rule
//! matches a fixed shape of two operands, so it cannot combine `x` and `x`
//! in `x + y + x`. This module flattens a sum or a product into a list of
//! operands, combines the operands that are alike, and builds the result
//! again.

use crate::TyValue;
use crate::ast::{Binary, BinaryOp, Node, Unary, UnaryOp};
use num::{BigInt, BigRational, Integer, One, Signed, ToPrimitive, Zero};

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
pub fn sum_terms(n: &Node) -> Vec<(Sign, &Node)> {
    fn collect<'a>(n: &'a Node, sign: Sign, out: &mut Vec<(Sign, &'a Node)>) {
        match n {
            Node::Binary(b) if b.op == BinaryOp::Add => {
                collect(b.lhs(), sign, out);
                collect(b.rhs(), sign, out);
            }
            Node::Binary(b) if b.op == BinaryOp::Sub => {
                collect(b.lhs(), sign, out);
                collect(b.rhs(), sign.flip(), out);
            }
            Node::Unary(u) if u.op == UnaryOp::Negate => collect(u.operand(), sign.flip(), out),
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
pub fn product_factors(n: &Node) -> Vec<(Side, &Node)> {
    fn collect<'a>(n: &'a Node, side: Side, out: &mut Vec<(Side, &'a Node)>) {
        match n {
            Node::Binary(b) if b.op == BinaryOp::Mul => {
                collect(b.lhs(), side, out);
                collect(b.rhs(), side, out);
            }
            Node::Binary(b) if b.op == BinaryOp::Div => {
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
/// pow(x, 2)` is `pow(x, 3) * y`. A power of a product with a constant
/// integer exponent combines through its factors: `pow(x * y, 2) / x` is
/// `x * pow(y, 2)`. The constant coefficients of a product reduce to a
/// fraction in lowest terms: `(6x) / 4` is `(3 * x) / 2`.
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
pub fn collect_like_terms(n: &mut Node) -> bool {
    collect_like_terms_with(n, Coefficients::default())
}

/// The form of the constant coefficient of a product that
/// [collect_like_terms_with] builds.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Coefficients {
    /// The numerator of a fractional coefficient is an integer factor of the
    /// numerator of the product. The denominator of the coefficient is an
    /// integer factor of the denominator of the product: `x / 2` and
    /// `(3 * x) / 4`. [collect_like_terms] uses this form.
    #[default]
    Split,
    /// The coefficient is one constant, and it is the first factor of the
    /// numerator of the product: `1/2 * x` and `3/4 * x`. A fitted constant
    /// stays a factor and does not become a divisor.
    Whole,
}

/// Combines the like terms of each sum and the like factors of each product
/// in the expression, as [collect_like_terms] does. `coefficients` is the
/// form of the constant coefficient of each product that changes. Returns
/// true if the expression changed.
///
/// With [Coefficients::Whole], a product changes also if its constant
/// factors are not one constant in front of the other factors.
///
/// ```
/// # use minicas_core::ast::{Coefficients, Node, collect_like_terms_with};
/// let half = Node::constant(Node::try_from("1 / 2").unwrap().finite_eval(&()).unwrap());
///
/// let mut n = Node::try_from("x / 2").unwrap();
/// assert!(collect_like_terms_with(&mut n, Coefficients::Whole));
/// assert_eq!(n, half.clone() * Node::var("x"));
///
/// let mut n = half.clone() * Node::var("x");
/// assert!(!collect_like_terms_with(&mut n, Coefficients::Whole));
/// assert!(collect_like_terms_with(&mut n, Coefficients::Split));
/// assert_eq!(n, Node::try_from("x / 2").unwrap());
/// ```
pub fn collect_like_terms_with(n: &mut Node, coefficients: Coefficients) -> bool {
    n.get_mut(std::iter::empty())
        .map(|n| collect_recursive(n, None, coefficients))
        .expect("an empty path refers to the node itself")
}

/// The kind of an associative and commutative expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// A tree of additions, subtractions and negations.
    Sum,
    /// A tree of multiplications and divisions.
    Product,
}

/// Returns the kind of expression that the root node of `n` is part of.
pub(super) fn kind(n: &Node) -> Option<Kind> {
    match n {
        Node::Binary(b) => match b.op {
            BinaryOp::Add | BinaryOp::Sub => Some(Kind::Sum),
            BinaryOp::Mul | BinaryOp::Div => Some(Kind::Product),
            _ => None,
        },
        Node::Unary(u) if u.op == UnaryOp::Negate => Some(Kind::Sum),
        _ => None,
    }
}

/// Combines the like terms and factors in `n`. `parent` is the kind of the
/// parent node of `n`. Returns true if `n` changed.
fn collect_recursive(n: &mut Node, parent: Option<Kind>, coefficients: Coefficients) -> bool {
    let kind = kind(n);
    // Combine the subexpressions first. Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| collect_recursive(child, kind, coefficients))
        .fold(false, |changed, child_changed| changed | child_changed);

    // Only the root node of a sum or a product combines its terms. A node
    // with a parent of the same kind is an inner node of the same sum or
    // product.
    // A result that is equal to `n` is not a change. For example, `1 / x`
    // becomes `1 / x` again.
    let combined = match kind {
        _ if kind == parent => None,
        Some(Kind::Sum) => combine_sum(n, coefficients),
        Some(Kind::Product) => combine_product(n, coefficients),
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
pub(super) fn rational(n: &Node) -> Option<BigRational> {
    match n {
        Node::Unary(u) if u.op == UnaryOp::Negate => rational(u.operand()).map(|r| -r),
        _ => match n.as_const().map(|c| c.value()) {
            Some(TyValue::Rational(r)) => Some(r.clone()),
            _ => None,
        },
    }
}

/// Returns a constant node with the value.
pub(super) fn constant(value: BigRational) -> Node {
    Node::constant(TyValue::Rational(value))
}

/// Returns true if the node is a boolean constant. A sum or a product with
/// a boolean operand has no numeric value, so it does not change.
pub(super) fn is_bool(n: &Node) -> bool {
    matches!(n.as_const().map(|c| c.value()), Some(TyValue::Bool(_)))
}

/// Returns true if the two lists of factors are equal when the order is not
/// important. A factor that contains `±` is not equal to any factor.
fn same_factors(a: &[(Side, &Node)], b: &[(Side, &Node)]) -> bool {
    let count = |list: &[(Side, &Node)], factor: &(Side, &Node)| {
        list.iter().filter(|f| *f == factor).count()
    };
    a.len() == b.len()
        && a.iter()
            .all(|f| !f.1.has_plus_or_minus() && count(a, f) == count(b, f))
}

/// Returns the product of a positive constant and integer powers of bases.
/// The bases with a negative exponent go in the denominator. `coefficients`
/// selects where the constant coefficient goes. A coefficient of 1 is not a
/// factor. With no bases, the product is the constant.
pub(super) fn build_product(
    coefficient: &BigRational,
    powers: Vec<(Node, BigInt)>,
    coefficients: Coefficients,
) -> Node {
    if powers.is_empty() {
        return constant(coefficient.clone());
    }
    let power = |base: Node, exponent: BigInt| -> Node {
        if exponent.is_one() {
            base
        } else {
            Binary::pow(base, constant(BigRational::from_integer(exponent))).into()
        }
    };
    let product = |coefficient: BigRational, factors: Vec<Node>| -> Option<Node> {
        (!coefficient.is_one())
            .then(|| constant(coefficient))
            .into_iter()
            .chain(factors)
            .reduce(|acc, f| Binary::mul(acc, f).into())
    };
    let (numerator_coefficient, denominator_coefficient) = match coefficients {
        Coefficients::Split => (
            BigRational::from_integer(coefficient.numer().clone()),
            BigRational::from_integer(coefficient.denom().clone()),
        ),
        Coefficients::Whole => (coefficient.clone(), BigRational::one()),
    };
    let (positive, negative): (Vec<_>, Vec<_>) =
        powers.into_iter().partition(|(_, e)| e.is_positive());
    let numerator = product(
        numerator_coefficient,
        positive.into_iter().map(|(b, e)| power(b, e)).collect(),
    )
    .unwrap_or_else(|| constant(BigRational::one()));
    match product(
        denominator_coefficient,
        negative.into_iter().map(|(b, e)| power(b, -e)).collect(),
    ) {
        Some(denominator) => Binary::div(numerator, denominator).into(),
        None => numerator,
    }
}

/// Returns the base and the exponent of a factor. A power with a constant
/// integer exponent gives its operand and the exponent. Each other factor
/// is a base with the exponent 1.
pub(super) fn integer_power(factor: &Node) -> (&Node, BigInt) {
    factor
        .as_binary()
        .and_then(|b| match rational(b.rhs()) {
            Some(e) if b.op == BinaryOp::Pow && e.is_integer() => Some((b.lhs(), e.to_integer())),
            _ => None,
        })
        .unwrap_or((factor, BigInt::one()))
}

/// Returns the bases of a factor of a product with their exponents. A base
/// on the denominator side has a negative exponent.
///
/// A power of a product with a constant integer exponent gives each factor
/// of that product: `pow(x * y, 2)` gives `x` and `y` with the exponent 2.
/// A product with a constant factor stays one base.
pub(super) fn factor_powers(side: Side, factor: &Node) -> Vec<(&Node, BigInt)> {
    let (base, exponent) = integer_power(factor);
    let exponent = match side {
        Side::Numerator => exponent,
        Side::Denominator => -exponent,
    };
    let inner = product_factors(base);
    let is_power_of_product = !std::ptr::eq(base, factor)
        && inner.len() > 1
        && inner.iter().all(|(_, f)| rational(f).is_none());
    if is_power_of_product {
        inner
            .into_iter()
            .flat_map(|(side, f)| factor_powers(side, f))
            .map(|(base, inner_exponent)| (base, inner_exponent * &exponent))
            .collect()
    } else {
        vec![(base, exponent)]
    }
}

/// Returns true if the magnitude of the integer is a power of two.
fn is_power_of_two(x: &BigInt) -> bool {
    x.trailing_zeros()
        .is_some_and(|zeros| x.bits() == zeros + 1)
}

/// Returns the greatest common divisor of two integers. The result is not
/// negative.
///
/// A constant that comes from a float has a denominator that is a power of
/// two. If one integer is a power of two, the greatest common divisor is
/// the largest power of two that divides the two integers. The count of
/// the trailing zero bits gives that power. The general algorithm is much
/// slower for these integers.
///
/// The result is the same as the result of [Integer::gcd].
fn gcd(a: &BigInt, b: &BigInt) -> BigInt {
    match (a.trailing_zeros(), b.trailing_zeros()) {
        (Some(x), Some(y)) if is_power_of_two(a) || is_power_of_two(b) => BigInt::one() << x.min(y),
        // The significand of a float has 53 bits, so most other operands
        // have a magnitude of one machine integer. The algorithm for
        // machine integers does not allocate memory.
        _ => match (a.magnitude().to_u128(), b.magnitude().to_u128()) {
            (Some(x), Some(y)) => x.gcd(&y).into(),
            _ => Integer::gcd(a, b),
        },
    }
}

/// Returns the quotient of `x` and a divisor of `x`. A divisor of 1 is
/// frequent, and it needs no division.
fn divide(x: BigInt, divisor: &BigInt) -> BigInt {
    if divisor.is_one() { x } else { x / divisor }
}

/// Returns the product of two fractions. Each operand must be in lowest
/// terms with a positive denominator. The result is in lowest terms with a
/// positive denominator.
///
/// The numerator of one operand has no common divisor with its own
/// denominator. Thus the function divides each numerator and the
/// denominator of the other operand by their greatest common divisor, and
/// the products of the quotients are in lowest terms. The operands are
/// smaller than their products, so this is faster than the reduction of
/// the products.
fn multiply(a: BigRational, b: BigRational) -> BigRational {
    if a.is_one() {
        return b;
    }
    if b.is_one() {
        return a;
    }
    if a.is_zero() || b.is_zero() {
        return BigRational::zero();
    }
    let ((a_numer, a_denom), (b_numer, b_denom)) = (a.into_raw(), b.into_raw());
    let (g, h) = (gcd(&a_numer, &b_denom), gcd(&b_numer, &a_denom));
    BigRational::new_raw(
        divide(a_numer, &g) * divide(b_numer, &h),
        divide(a_denom, &h) * divide(b_denom, &g),
    )
}

/// Returns the sum of two fractions. Each operand must be in lowest terms
/// with a positive denominator. The result is in lowest terms with a
/// positive denominator.
///
/// The function uses [gcd], so it is faster than the operator `+` for
/// constants that come from floats.
fn add(a: BigRational, b: BigRational) -> BigRational {
    if a.is_zero() {
        return b;
    }
    if b.is_zero() {
        return a;
    }
    let ((a_numer, a_denom), (b_numer, b_denom)) = (a.into_raw(), b.into_raw());
    // With `g` as the greatest common divisor of the denominators, the sum
    // is `numer / (a_denom / g * b_denom)`. A common divisor of `numer`
    // and of that denominator is always a divisor of `g`.
    let g = gcd(&a_denom, &b_denom);
    let a_denom = divide(a_denom, &g);
    let numer = a_numer * divide(b_denom.clone(), &g) + b_numer * &a_denom;
    if numer.is_zero() {
        return BigRational::zero();
    }
    let h = gcd(&numer, &g);
    BigRational::new_raw(divide(numer, &h), a_denom * divide(b_denom, &h))
}

/// Returns the reciprocal of a fraction that is not zero. The fraction
/// must be in lowest terms with a positive denominator, and the result is
/// also.
fn reciprocal(value: BigRational) -> BigRational {
    let (numer, denom) = value.into_raw();
    if numer.is_negative() {
        BigRational::new_raw(-denom, -numer)
    } else {
        BigRational::new_raw(denom, numer)
    }
}

/// Returns the product of the constants, or `None` if the product divides
/// by zero.
pub(super) fn constant_product(
    constants: impl IntoIterator<Item = (Side, BigRational)>,
) -> Option<BigRational> {
    constants
        .into_iter()
        .try_fold(BigRational::one(), |acc, (side, c)| match side {
            Side::Numerator => Some(multiply(acc, c)),
            Side::Denominator => (!c.is_zero()).then(|| multiply(acc, reciprocal(c))),
        })
}

/// Returns the sum of the terms, in order. Each term has a flag that is
/// true if the sum subtracts the term. A sum with no terms is zero.
pub(super) fn build_sum(terms: impl IntoIterator<Item = (bool, Node)>) -> Node {
    terms
        .into_iter()
        .fold(None, |sum: Option<Node>, (negative, t)| {
            Some(match (sum, negative) {
                (None, false) => t,
                (None, true) => Unary::negate(t).into(),
                (Some(s), false) => Binary::add(s, t).into(),
                (Some(s), true) => Binary::sub(s, t).into(),
            })
        })
        .unwrap_or_else(|| constant(BigRational::zero()))
}

/// A term of a sum: a constant coefficient times a product of factors.
struct Term<'a> {
    coefficient: BigRational,
    /// The non-constant factors. A constant term has no factors.
    factors: Vec<(Side, &'a Node)>,
}

impl<'a> Term<'a> {
    /// Splits a term of a sum into a coefficient and the other factors.
    fn new(sign: Sign, term: &'a Node) -> Self {
        let (constants, factors): (Vec<_>, Vec<_>) = product_factors(term)
            .into_iter()
            .partition(|(_, f)| rational(f).is_some());
        let coefficient = constant_product(
            constants
                .iter()
                .filter_map(|(side, f)| rational(f).map(|c| (*side, c))),
        );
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
fn combine_sum(n: &Node, coefficients: Coefficients) -> Option<Node> {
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
                Some(group) => {
                    group.coefficient =
                        add(std::mem::take(&mut group.coefficient), term.coefficient);
                }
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
                build_product(&g.coefficient.abs(), powers, coefficients),
            )
        });
    Some(build_sum(signed_terms))
}

/// Returns the product with its like factors combined, or `None` if the
/// product does not change.
fn combine_product(n: &Node, coefficients: Coefficients) -> Option<Node> {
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
    let coefficient = constant_product(constants.iter().cloned())?;
    if coefficient.is_zero() {
        return Some(constant(BigRational::zero()));
    }

    // Each other factor is a base raised to an integer exponent. Add the
    // exponents of the factors with the same base.
    let separate_powers: Vec<(&Node, BigInt)> = factors
        .iter()
        .filter(|(_, f)| rational(f).is_none())
        .flat_map(|(side, factor)| factor_powers(*side, factor))
        .collect();
    let separate_count = separate_powers.len() + constants.len();
    let powers = separate_powers.into_iter().fold(
        Vec::<(&Node, BigInt)>::new(),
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
    let powers: Vec<(Node, BigInt)> = powers
        .into_iter()
        .filter(|(_, e)| !e.is_zero())
        .map(|(b, e)| (b.clone(), e))
        .collect();

    // The product changes if it has fewer factors, or if its constants
    // change. For example, `(2x) / 4` becomes `x / 2`. The factors of a
    // power of a product count separately, so `pow(x * y, 2) / x` becomes
    // `x * pow(y, 2)`, and `pow(x * y, 2) * z` does not change.
    let magnitude = coefficient.abs();
    let new_constants: Vec<(Side, BigRational)> = match coefficients {
        Coefficients::Split => vec![
            (
                Side::Numerator,
                BigRational::from_integer(magnitude.numer().clone()),
            ),
            (
                Side::Denominator,
                BigRational::from_integer(magnitude.denom().clone()),
            ),
        ],
        Coefficients::Whole => vec![(Side::Numerator, magnitude.clone())],
    }
    .into_iter()
    .filter(|(_, c)| !c.is_one())
    .collect();
    let old_constants: Vec<(Side, BigRational)> = constants
        .into_iter()
        .map(|(side, c)| (side, c.abs()))
        .collect();
    let count = (powers.len() + new_constants.len()).max(1);
    if count > separate_count || (count == separate_count && old_constants == new_constants) {
        return None;
    }

    let product = build_product(&magnitude, powers, coefficients);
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
    fn powers_of_products_combine_through_their_factors() {
        collects("pow(x * y, 2) / x", "x * pow(y, 2)");
        collects("pow(x / y, 2) * y", "pow(x, 2) / y");
        collects("pow(x * y, 2) * pow(x, -2)", "pow(y, 2)");
        collects("pow(pow(x * y, 2) * z, 2) / z", "pow(x, 4) * pow(y, 4) * z");
        unchanged("pow(x * y, 2) * z");
        unchanged("pow(x * y, 2)");
        unchanged("pow(2x, 2) / x");
        unchanged("pow(x * y, n) / x");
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

    #[test]
    fn random_expressions_keep_their_values() {
        use crate::testing::{Operators, difference, expressions};
        let mut changed = 0;
        for operators in [Operators::Polynomial, Operators::Exact] {
            for original in expressions(0xc0ec, 4000, 4, operators) {
                let mut n = original.clone();
                let reported = collect_like_terms(&mut n);
                assert_eq!(reported, n != original, "`{original}` became `{n}`");
                assert_eq!(difference(&original, &n), None);
                changed += usize::from(reported);
            }
        }
        assert!(changed > 1000, "only {changed} expressions changed");
    }

    #[test]
    fn add_is_equal_to_the_operator() {
        let float = |f: f64| BigRational::from_float(f).unwrap();
        let ratio = |numer: i64, denom: i64| BigRational::new(numer.into(), denom.into());
        let values = [
            ratio(0, 1),
            ratio(1, 1),
            ratio(-1, 1),
            ratio(6, 1),
            ratio(1, 3),
            ratio(-1, 3),
            ratio(1, 6),
            ratio(5, 12),
            ratio(-9, 4),
            ratio(1, 1024),
            float(2.37),
            float(-2.37),
            float(-0.1),
            float(1e-300),
            float(3e200),
            float(0.75),
        ];
        for a in &values {
            for b in &values {
                let sum = add(a.clone(), b.clone());
                let expected = a + b;
                assert_eq!(
                    (sum.numer(), sum.denom()),
                    (expected.numer(), expected.denom()),
                    "{a} + {b}"
                );
            }
        }
    }

    #[test]
    fn multiply_is_equal_to_the_operator() {
        let float = |f: f64| BigRational::from_float(f).unwrap();
        let ratio = |numer: i64, denom: i64| BigRational::new(numer.into(), denom.into());
        let values = [
            ratio(0, 1),
            ratio(1, 1),
            ratio(-1, 1),
            ratio(6, 1),
            ratio(-8, 1),
            ratio(1, 3),
            ratio(-2, 3),
            ratio(9, 4),
            ratio(1, 1024),
            ratio(35, 12),
            float(2.37),
            float(-0.1),
            float(1e-300),
            float(3e200),
            float(0.75),
        ];
        for a in &values {
            for b in &values {
                let product = multiply(a.clone(), b.clone());
                // The comparison of the parts finds a fraction that is not
                // in lowest terms. The operator `==` does not.
                let expected = a * b;
                assert_eq!(
                    (product.numer(), product.denom()),
                    (expected.numer(), expected.denom()),
                    "{a} * {b}"
                );
            }
        }
    }

    #[test]
    fn gcd_is_equal_to_the_general_algorithm() {
        let big = |shift: u32| (BigInt::from(0x1234_5678_9abc_def1_u64) << shift) * 45;
        let values = [
            BigInt::zero(),
            BigInt::one(),
            BigInt::from(-1),
            BigInt::from(12),
            BigInt::from(-18),
            BigInt::from(1024),
            BigInt::from(-64),
            BigInt::one() << 200,
            BigInt::from(u128::MAX),
            BigInt::from(u128::MAX) + 1,
            big(3),
            big(100),
            -big(150),
        ];
        for a in &values {
            for b in &values {
                assert_eq!(gcd(a, b), Integer::gcd(a, b), "gcd({a}, {b})");
            }
        }
    }

    #[test]
    fn constant_product_is_in_lowest_terms() {
        let float = |f: f64| BigRational::from_float(f).unwrap();
        let third = BigRational::new(1.into(), 3.into());
        let constants = [
            (Side::Numerator, float(2.37)),
            (Side::Denominator, float(-0.3)),
            (Side::Numerator, third.clone()),
            (Side::Denominator, BigRational::from_integer(12.into())),
            (Side::Numerator, float(48.0)),
        ];
        let product = constant_product(constants.clone()).unwrap();
        let expected =
            float(2.37) / float(-0.3) * third / BigRational::from_integer(12.into()) * float(48.0);
        assert_eq!(
            (product.numer(), product.denom()),
            (expected.numer(), expected.denom())
        );
        assert_eq!(
            constant_product([(Side::Denominator, BigRational::zero())]),
            None
        );
    }

    /// Returns the product of the constant `numer / denom` and the factor.
    fn times(numer: i64, denom: i64, factor: Node) -> Node {
        constant(BigRational::new(numer.into(), denom.into())) * factor
    }

    #[test]
    fn whole_coefficient_is_one_constant() {
        let whole = |s: &str| {
            let mut n = Node::try_from(s).unwrap();
            collect_like_terms_with(&mut n, Coefficients::Whole);
            n
        };
        let x = Node::var("x");
        assert_eq!(whole("x / 2"), times(1, 2, x.clone()));
        assert_eq!(whole("1 / 2 * x"), times(1, 2, x.clone()));
        assert_eq!(whole("(6x) / 4"), times(3, 2, x.clone()));
        assert_eq!(whole("x / 2 + x"), times(3, 2, x.clone()));
        assert_eq!(whole("x / 2 - x"), -times(1, 2, x.clone()));
        assert_eq!(
            whole("x / (2y)"),
            Binary::div(times(1, 2, x.clone()), Node::var("y")).into()
        );
        assert_eq!(whole("(6x) / 3"), Node::try_from("2x").unwrap());
    }

    #[test]
    fn whole_coefficient_does_not_change() {
        let x = Node::var("x");
        for original in [
            times(1, 2, x.clone()),
            times(-3, 4, x.clone()),
            Node::try_from("2x").unwrap(),
            Node::try_from("1 / x").unwrap(),
        ] {
            let mut n = original.clone();
            assert!(
                !collect_like_terms_with(&mut n, Coefficients::Whole),
                "`{original}` became `{n}`"
            );
        }
    }

    #[test]
    fn random_expressions_keep_their_values_with_whole_coefficients() {
        use crate::testing::{Operators, difference, expressions};
        for original in expressions(0xc0ef, 4000, 4, Operators::Exact) {
            let mut n = original.clone();
            let reported = collect_like_terms_with(&mut n, Coefficients::Whole);
            assert_eq!(reported, n != original, "`{original}` became `{n}`");
            assert_eq!(difference(&original, &n), None);
            let calls = (0..=10)
                .take_while(|_| collect_like_terms_with(&mut n, Coefficients::Whole))
                .count();
            assert!(calls <= 10, "`{original}` still changes: `{n}`");
        }
    }

    #[test]
    fn random_expressions_reach_a_fixed_point() {
        use crate::testing::{Operators, expressions};
        for original in expressions(0xf1ed, 3000, 5, Operators::Polynomial) {
            let mut n = original.clone();
            let calls = (0..=10).take_while(|_| collect_like_terms(&mut n)).count();
            assert!(calls <= 10, "`{original}` still changes: `{n}`");
        }
    }
}

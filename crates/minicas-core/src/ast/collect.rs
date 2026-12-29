//! Collection of like terms in sums and of like factors in products.
//!
//! Addition and multiplication are associative and commutative, so the
//! terms of a sum can be in any order and any grouping. A rewrite rule
//! matches a fixed shape of two operands, so it cannot combine `x` and `x`
//! in `x + y + x`. This module flattens a sum or a product into a list of
//! operands, combines the operands that are alike, and builds the result
//! again.
//!
//! An embedding whose entries are all numeric constants is a table of
//! constants. A constant coefficient of the table multiplies into the
//! entries, and a constant term in the same sum adds to the entries.
//!
//! Two embeddings with the same selector select the entries at the same
//! position, so an operation on the two embeddings is one embedding of
//! the operation on each pair of entries. A factor that each entry of an
//! embedding has moves out of the embedding. A term that each entry has
//! moves out of an embedding that is a term of a sum. The constants
//! move into the embeddings and the other subexpressions move out, so the
//! two changes do not undo each other.
//!
//! A constant embedding is also a coefficient. The terms of a sum that
//! differ only in such a coefficient combine. An operation on a constant
//! embedding and a constant is one embedding of the results.
//!
//! An entry of an embedding has a value only when the selector has the
//! variant of that entry. An embedding in the entry with the same selector
//! thus always selects the entry at the same position, and that entry
//! replaces it.

use crate::ast::{Binary, BinaryOp, Embed, Node, Unary, UnaryOp, Var};
use crate::{Ty, TyValue};
use num::{BigInt, BigRational, Integer, One, Signed, ToPrimitive, Zero};
use std::iter::once;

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
/// An embedding whose entries are all numeric constants takes the constants
/// around it. In a product, the constant factors multiply into the entries:
/// `2 * a[Yes: 1, No: 3]` is `a[Yes: 2, No: 6]`. In a sum, the constant
/// terms add to the entries of the first such embedding, and the embeddings
/// with the same selector add entry by entry: `a[Yes: 1, No: 3] - 1 +
/// a[Yes: 0, No: 2]` is `a[Yes: 0, No: 4]`. The sum subtracts no such
/// embedding: `x - a[Yes: 1, No: 3]` is `x + a[Yes: -1, No: -3]`. An
/// embedding whose entries are equal after the addition is a constant
/// term: `x + a[Yes: 1, No: 3] + a[Yes: 2, No: 0]` is `x + 3`. The
/// embedding must be in the numerator of the product. An embedding with an
/// entry that is not a constant does not change.
///
/// Two embeddings with the same selector in a sum, in a product, or as the
/// operands of `pow`, `root`, `min`, `max` or `%` become one embedding:
/// `a[Yes: x, No: 1] * a[Yes: 2, No: y]` is `a[Yes: x * 2, No: 1 * y]`.
/// A comparison of two embeddings does not change, because the result
/// would be an embedding with boolean entries. A term that is not a
/// constant moves out of an embedding if each entry has it: `a[Yes: t + 1,
/// No: t + 3]` is `t + a[Yes: 1, No: 3]`, but only if the embedding is a
/// term of a sum or the whole expression. A factor that is not a constant
/// moves out of an embedding if each entry has it: `a[Yes: 2t, No: 3t]` is
/// `a[Yes: 2, No: 3] * t`. A term or a factor that contains `±` does not
/// move. A negation of an entry does not hide a common factor:
/// `a[Yes: t, No: -t]` is `a[Yes: 1, No: -1] * t`.
///
/// An embedding whose entries are all numeric constants is a coefficient of
/// a term. The terms of a sum that differ only in such a coefficient, or
/// in a constant coefficient, combine if the embeddings have the same
/// selector: `a[Yes: 1, No: 2] * x + 3x` is `a[Yes: 4, No: 5] * x`.
///
/// An operation on such an embedding and a constant becomes one embedding
/// of the results, for `pow`, `root`, `min`, `max`, `rem` and the absolute
/// value: `pow(a[Yes: 2, No: 3], 2)` is `a[Yes: 4, No: 9]`. A comparison
/// of the embedding and a constant becomes a boolean constant if each entry
/// gives the same result: `a[Yes: 1, No: 3] > 0` is `true`. The operation
/// does not change if it has no value for one of the entries.
///
/// An embedding in an entry of an embedding with the same selector becomes
/// its entry at the same position: `a[Yes: a[Yes: x, No: y], No: z]` is
/// `a[Yes: x, No: z]`.
///
/// Apart from these embeddings, a sum changes only if it has fewer terms
/// after the combination. A product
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
    let selected = select_nested_entries(n);
    let collected = n
        .get_mut(std::iter::empty())
        .map(|n| collect_recursive(n, Parent::Root, coefficients))
        .expect("an empty path refers to the node itself");
    selected || collected
}

/// Returns true if an entry of an embedding contains an embedding with the
/// same selector. `selectors` has the selector of each embedding that
/// contains `n` in an entry. The function allocates memory only if the
/// expression has an embedding.
fn has_nested_selector<'a>(n: &'a Node, selectors: &mut Vec<&'a Var>) -> bool {
    match n {
        Node::Embed(e) if selectors.contains(&&e.selector) => true,
        Node::Embed(e) => {
            selectors.push(&e.selector);
            let found = e
                .entries
                .iter()
                .any(|entry| has_nested_selector(entry, selectors));
            selectors.pop();
            found
        }
        _ => n.child_indices().any(|index| {
            n.child(index)
                .is_some_and(|child| has_nested_selector(child, selectors))
        }),
    }
}

/// Replaces each embedding in `n` that has the selector of an embedding
/// around it with its entry at the selected position. `selected` has the
/// selector and the position of the entry for each embedding that contains
/// `n` in an entry.
fn select_entries(n: &mut Node, selected: &mut Vec<(Var, usize)>) {
    let Node::Embed(e) = n else {
        n.children_mut()
            .for_each(|child| select_entries(child, selected));
        return;
    };
    let position = selected
        .iter()
        .find(|(selector, _)| *selector == e.selector)
        .map(|(_, position)| *position);
    match position {
        Some(position) => {
            *n = e.entries.swap_remove(position);
            // The entry can be an embedding with the same selector again.
            select_entries(n, selected);
        }
        None => {
            let depth = selected.len();
            selected.push((e.selector.clone(), 0));
            for (position, entry) in e.entries.iter_mut().enumerate() {
                selected[depth].1 = position;
                select_entries(entry, selected);
            }
            selected.pop();
        }
    }
}

/// Replaces each embedding in an entry of an embedding with the same
/// selector with its entry at the same position:
/// `a[Yes: a[Yes: x, No: y], No: z]` is `a[Yes: x, No: z]`. The value of the
/// outer entry is necessary only when the selector has the variant of that
/// entry, and the inner embedding then selects the entry of that variant.
/// Returns true if the expression changed.
fn select_nested_entries(n: &mut Node) -> bool {
    let nested = has_nested_selector(n, &mut Vec::new());
    if nested {
        select_entries(n, &mut Vec::new());
    }
    nested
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

/// The parent of a node in [collect_recursive].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// The node is the root node of the expression.
    Root,
    /// The node has a parent node. The parent node is part of an
    /// expression of this kind, or of no associative and commutative kind.
    Node(Option<Kind>),
}

/// Combines the like terms and factors in `n`. `parent` is the parent of
/// `n`. Returns true if `n` changed.
fn collect_recursive(n: &mut Node, parent: Parent, coefficients: Coefficients) -> bool {
    let kind = kind(n);
    // Combine the subexpressions first. Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| collect_recursive(child, Parent::Node(kind), coefficients))
        .fold(false, |changed, child_changed| changed | child_changed);

    // Only the root node of a sum or a product combines its terms. A node
    // with a parent of the same kind is an inner node of the same sum or
    // product.
    // A result that is equal to `n` is not a change. For example, `1 / x`
    // becomes `1 / x` again.
    let combined = match kind {
        Some(_) if parent == Parent::Node(kind) => None,
        Some(Kind::Sum) => combine_sum(n, coefficients),
        Some(Kind::Product) => combine_product(n, coefficients),
        None => match n {
            // A common term moves out only into a sum. In a product or in
            // another operation, the term would make a new sum inside the
            // operation, and the cancellation of terms expands each such
            // sum again in each pass.
            Node::Embed(embed) => matches!(parent, Parent::Root | Parent::Node(Some(Kind::Sum)))
                .then(|| pull_common_terms(embed))
                .flatten()
                .or_else(|| pull_common_factors(embed)),
            Node::Binary(b) => {
                combine_embedding_operands(b).or_else(|| constant_embedding_operation(b))
            }
            Node::Unary(u) => constant_embedding_abs(u),
            _ => None,
        },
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

/// Returns true if the node is a rational constant or a negated rational
/// constant. The test is the same as `rational(n).is_some()`, but it does
/// not copy the value, so it does not allocate memory.
fn is_rational(n: &Node) -> bool {
    match n {
        Node::Unary(u) if u.op == UnaryOp::Negate => is_rational(u.operand()),
        _ => matches!(n.as_const().map(|c| c.value()), Some(TyValue::Rational(_))),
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

/// Returns the embedding and the values of its entries, if the node is an
/// embedding whose entries are all numeric constants.
fn constant_table(n: &Node) -> Option<(&Embed, Vec<BigRational>)> {
    n.as_embed().and_then(|embed| {
        embed
            .entries
            .iter()
            .map(rational)
            .collect::<Option<Vec<_>>>()
            .map(|values| (embed, values))
    })
}

/// Returns the embedding if the node is an embedding whose entries are all
/// numeric constants. The test is the same as `constant_table(n)`, but it
/// does not copy the values, so it does not allocate memory.
fn as_constant_table(n: &Node) -> Option<&Embed> {
    n.as_embed()
        .filter(|embed| embed.entries.iter().all(is_rational))
}

/// Returns true if two constant nodes have the same value. Each node must
/// be a rational constant or a negated rational constant. The function
/// copies a value only if exactly one of the nodes is negated.
fn same_rational(a: &Node, b: &Node) -> bool {
    fn parts(n: &Node) -> Option<(bool, &BigRational)> {
        match n {
            Node::Unary(u) if u.op == UnaryOp::Negate => {
                parts(u.operand()).map(|(negated, r)| (!negated, r))
            }
            _ => match n.as_const().map(|c| c.value()) {
                Some(TyValue::Rational(r)) => Some((false, r)),
                _ => None,
            },
        }
    }
    match (parts(a), parts(b)) {
        (Some((x_negated, x)), Some((y_negated, y))) if x_negated == y_negated => x == y,
        (Some((_, x)), Some((_, y))) => *x == -y.clone(),
        _ => false,
    }
}

/// Returns true if [merge_embeddings] changes the sum. The sum must have a
/// constant embedding. Also the sum must have a constant term, subtract a
/// constant embedding, have a constant embedding with equal entries, or
/// have two constant embeddings with the same selector. The test does not
/// allocate memory in most cases, and most sums in each pass do not
/// change.
fn merge_embeddings_has_work(terms: &[(Sign, &Node)]) -> bool {
    let tables = || {
        terms
            .iter()
            .filter_map(|(sign, t)| as_constant_table(t).map(|embed| (*sign, embed)))
    };
    let is_uniform = |embed: &Embed| {
        embed
            .entries
            .windows(2)
            .all(|pair| same_rational(&pair[0], &pair[1]))
    };
    let same_selector = |embed: &Embed| {
        tables()
            .filter(|(_, other)| other.selector == embed.selector)
            .nth(1)
            .is_some()
    };
    tables().next().is_some()
        && (terms.iter().any(|(_, t)| is_rational(t))
            || tables().any(|(sign, embed)| {
                sign == Sign::Minus || is_uniform(embed) || same_selector(embed)
            }))
}

/// Returns an embedding with the selector of `embed`. Its entries are
/// constants with the values, in order.
fn table(embed: &Embed, values: impl IntoIterator<Item = BigRational>) -> Node {
    Embed {
        selector: embed.selector.clone(),
        entries: values.into_iter().map(constant).collect(),
    }
    .into()
}

/// A term of a sum that is an embedding whose entries are all numeric
/// constants.
struct TableTerm<'a> {
    /// The position of the term in the sum.
    position: usize,
    embed: &'a Embed,
    /// The values of the entries, with the sign of the term applied.
    values: Vec<BigRational>,
}

/// Adds the constant terms of a sum and the embeddings with the same
/// selector into one embedding for each selector. Only an embedding whose
/// entries are all numeric constants takes part. The first such embedding
/// in the sum takes the constant terms. The other terms keep their order
/// and their signs.
///
/// An embedding whose entries are equal after the addition is a constant
/// term. With no other embedding, the constant is the last term of the sum.
///
/// Returns `None` if the sum has no such embedding, or if the sum does not
/// change. The sum changes if it has a constant term, if two of the
/// embeddings have the same selector, if it subtracts one of the
/// embeddings, or if the entries of one of the embeddings are equal.
fn merge_embeddings(terms: &[(Sign, &Node)]) -> Option<Node> {
    if !merge_embeddings_has_work(terms) {
        return None;
    }
    let signed = |sign: Sign, value: BigRational| match sign {
        Sign::Plus => value,
        Sign::Minus => -value,
    };
    let tables: Vec<TableTerm> = terms
        .iter()
        .enumerate()
        .filter_map(|(position, (sign, t))| {
            constant_table(t).map(|(embed, values)| TableTerm {
                position,
                embed,
                values: values.into_iter().map(|v| signed(*sign, v)).collect(),
            })
        })
        .collect();
    if tables.is_empty() {
        return None;
    }
    let constants: Vec<BigRational> = terms
        .iter()
        .filter_map(|(sign, t)| rational(t).map(|c| signed(*sign, c)))
        .collect();
    let table_positions: Vec<usize> = tables.iter().map(|t| t.position).collect();
    let is_subtracted = table_positions
        .iter()
        .any(|position| terms[*position].0 == Sign::Minus);

    // Add the entries of the embeddings with the same selector. The
    // selectors are equal, so the enumeration types are equal, and the
    // embeddings have the same number of entries.
    let merged = tables
        .into_iter()
        .fold(Vec::<TableTerm>::new(), |mut merged, term| {
            match merged
                .iter_mut()
                .find(|m| m.embed.selector == term.embed.selector)
            {
                Some(m) => {
                    m.values = std::mem::take(&mut m.values)
                        .into_iter()
                        .zip(term.values)
                        .map(|(a, b)| add(a, b))
                        .collect();
                }
                None => merged.push(term),
            }
            merged
        });
    // An embedding with equal entries has the value of that entry for each
    // variant, so it is a constant term.
    let is_uniform = |m: &TableTerm| m.values.windows(2).all(|pair| pair[0] == pair[1]);
    let (uniform, mut merged): (Vec<TableTerm>, Vec<TableTerm>) =
        merged.into_iter().partition(is_uniform);
    if constants.is_empty()
        && uniform.is_empty()
        && merged.len() == table_positions.len()
        && !is_subtracted
    {
        return None;
    }

    let offset = constants
        .into_iter()
        .chain(
            uniform
                .into_iter()
                .filter_map(|m| m.values.into_iter().next()),
        )
        .fold(BigRational::zero(), add);
    // The first embedding takes the constant. With no embedding, the
    // constant is the last term of the sum.
    let constant_term = match merged.first_mut() {
        Some(first) => {
            first.values = std::mem::take(&mut first.values)
                .into_iter()
                .map(|v| add(v, offset.clone()))
                .collect();
            None
        }
        None => Some((offset.is_negative(), constant(offset.abs()))),
    };

    let rebuilt = terms
        .iter()
        .enumerate()
        .filter_map(|(position, (sign, t))| {
            if rational(t).is_some() {
                None
            } else if table_positions.contains(&position) {
                merged
                    .iter()
                    .find(|m| m.position == position)
                    .map(|m| (false, table(m.embed, m.values.iter().cloned())))
            } else {
                Some((*sign == Sign::Minus, (*t).clone()))
            }
        })
        .chain(constant_term);
    Some(build_sum(rebuilt))
}

/// Multiplies the constant factors of a product into the entries of an
/// embedding whose entries are all numeric constants. The embedding is the
/// first such factor in the numerator of the product. The other factors
/// that are not constants stay.
///
/// Returns `None` if the product has no such embedding or no constant
/// factor, if a constant divisor is zero, or if the constant coefficient
/// is zero.
fn scale_embedding(factors: &[(Side, &Node)]) -> Option<Node> {
    // Test for a constant factor and a constant embedding first. The tests
    // do not copy the values of the constants, so they do not allocate
    // memory.
    let has_table = factors
        .iter()
        .any(|(side, f)| *side == Side::Numerator && as_constant_table(f).is_some());
    if !has_table || !factors.iter().any(|(_, f)| is_rational(f)) {
        return None;
    }
    let (position, embed, values) =
        factors
            .iter()
            .enumerate()
            .find_map(|(position, (side, f))| {
                (*side == Side::Numerator)
                    .then(|| constant_table(f))
                    .flatten()
                    .map(|(embed, values)| (position, embed, values))
            })?;
    let constants: Vec<(Side, BigRational)> = factors
        .iter()
        .filter_map(|(side, f)| rational(f).map(|c| (*side, c)))
        .collect();
    if constants.is_empty() {
        return None;
    }
    let coefficient = constant_product(constants).filter(|c| !c.is_zero())?;
    let scaled = table(
        embed,
        values.into_iter().map(|v| multiply(coefficient.clone(), v)),
    );
    let exponent = |side: Side| match side {
        Side::Numerator => BigInt::one(),
        Side::Denominator => -BigInt::one(),
    };
    let powers = factors
        .iter()
        .enumerate()
        .filter(|(_, (_, f))| rational(f).is_none())
        .map(|(i, (side, f))| {
            if i == position {
                (scaled.clone(), BigInt::one())
            } else {
                ((*f).clone(), exponent(*side))
            }
        })
        .collect();
    Some(build_product(
        &BigRational::one(),
        powers,
        Coefficients::Split,
    ))
}

/// Returns an embedding with the selector of `embed` and the entries.
fn with_entries(embed: &Embed, entries: impl IntoIterator<Item = Node>) -> Node {
    Embed {
        selector: embed.selector.clone(),
        entries: entries.into_iter().collect(),
    }
    .into()
}

/// Returns, for each position of an entry, the entry of each embedding at
/// that position. The embeddings must have the same selector, so they have
/// the same number of entries.
fn entries_by_position<'a>(embeds: &[&'a Embed]) -> impl Iterator<Item = Vec<&'a Node>> {
    let mut columns: Vec<_> = embeds.iter().map(|e| e.entries.iter()).collect();
    std::iter::from_fn(move || {
        columns
            .iter_mut()
            .map(Iterator::next)
            .collect::<Option<Vec<_>>>()
    })
}

/// Returns the product of the factors. The factors on the denominator side
/// divide the product of the factors on the numerator side. A product with
/// no factors on the numerator side has the numerator 1.
fn raw_product(factors: impl IntoIterator<Item = (Side, Node)>) -> Node {
    let (numerator, denominator): (Vec<_>, Vec<_>) = factors
        .into_iter()
        .partition(|(side, _)| *side == Side::Numerator);
    let multiply_all = |factors: Vec<(Side, Node)>| {
        factors
            .into_iter()
            .map(|(_, f)| f)
            .reduce(|acc, f| Binary::mul(acc, f).into())
    };
    let numerator = multiply_all(numerator).unwrap_or_else(|| constant(BigRational::one()));
    match multiply_all(denominator) {
        Some(denominator) => Binary::div(numerator, denominator).into(),
        None => numerator,
    }
}

/// Returns the position of each group of embeddings with the same selector,
/// for the groups with more than one embedding. `items` is the list of
/// terms of a sum or factors of a product.
fn selector_groups<T>(items: &[(T, &Node)]) -> Vec<Vec<usize>> {
    // Most sums and products have fewer than two embeddings. The test does
    // not allocate memory.
    if items
        .iter()
        .filter(|(_, n)| n.as_embed().is_some())
        .nth(1)
        .is_none()
    {
        return Vec::new();
    }
    items
        .iter()
        .enumerate()
        .filter_map(|(position, (_, n))| n.as_embed().map(|e| (position, e)))
        .fold(
            Vec::<(&Embed, Vec<usize>)>::new(),
            |mut groups, (position, embed)| {
                match groups
                    .iter_mut()
                    .find(|(e, _)| e.selector == embed.selector)
                {
                    Some((_, positions)) => positions.push(position),
                    None => groups.push((embed, vec![position])),
                }
                groups
            },
        )
        .into_iter()
        .map(|(_, positions)| positions)
        .filter(|positions| positions.len() > 1)
        .collect()
}

/// Returns the items with each group of embeddings replaced by one
/// embedding. The first embedding of a group takes the place of the group.
/// `merge` returns the item for the embeddings at the positions of a group.
fn merge_groups<T: Copy>(
    items: &[(T, &Node)],
    groups: &[Vec<usize>],
    merge: impl Fn(&[usize]) -> (T, Node),
) -> Vec<(T, Node)> {
    items
        .iter()
        .enumerate()
        .filter_map(|(position, (tag, n))| {
            match groups.iter().find(|group| group.contains(&position)) {
                Some(group) if group[0] == position => Some(merge(group)),
                Some(_) => None,
                None => Some((*tag, (*n).clone())),
            }
        })
        .collect()
}

/// Adds the embeddings with the same selector in a sum, entry by entry.
/// The sum of two constant entries is a constant. Returns `None` if no two
/// embeddings in the sum have the same selector.
fn merge_sum_selectors(terms: &[(Sign, &Node)]) -> Option<Node> {
    let groups = selector_groups(terms);
    if groups.is_empty() {
        return None;
    }
    let merge = |group: &[usize]| {
        let embeds: Vec<&Embed> = group
            .iter()
            .filter_map(|position| terms[*position].1.as_embed())
            .collect();
        let signs: Vec<Sign> = group.iter().map(|position| terms[*position].0).collect();
        let entries = entries_by_position(&embeds).map(|column| {
            let signed: Vec<(Sign, &Node)> = signs.iter().copied().zip(column).collect();
            signed
                .iter()
                .map(|(sign, entry)| {
                    rational(entry).map(|c| match sign {
                        Sign::Plus => c,
                        Sign::Minus => -c,
                    })
                })
                .collect::<Option<Vec<_>>>()
                .map(|values| constant(values.into_iter().fold(BigRational::zero(), add)))
                .unwrap_or_else(|| {
                    // The constant terms add to one constant. It is the last
                    // term, as in [combine_sum], and the sum subtracts a
                    // negative constant.
                    let (constants, others): (Vec<_>, Vec<_>) = signed
                        .into_iter()
                        .partition(|(_, entry)| is_rational(entry));
                    let offset = constants
                        .into_iter()
                        .filter_map(|(sign, entry)| {
                            rational(entry).map(|c| match sign {
                                Sign::Plus => c,
                                Sign::Minus => -c,
                            })
                        })
                        .fold(BigRational::zero(), add);
                    build_sum(
                        others
                            .into_iter()
                            .map(|(sign, entry)| (sign == Sign::Minus, entry.clone()))
                            .chain(
                                (!offset.is_zero())
                                    .then(|| (offset.is_negative(), constant(offset.abs()))),
                            ),
                    )
                })
        });
        (Sign::Plus, with_entries(embeds[0], entries))
    };
    Some(build_sum(
        merge_groups(terms, &groups, merge)
            .into_iter()
            .map(|(sign, t)| (sign == Sign::Minus, t)),
    ))
}

/// Multiplies the embeddings with the same selector in a product, entry by
/// entry. The merged embedding is on the side of the first embedding of
/// the group. An entry of an embedding on the other side divides the
/// merged entry. The product of constant entries is a constant. Returns
/// `None` if no two embeddings in the product have the same selector.
fn merge_product_selectors(factors: &[(Side, &Node)]) -> Option<Node> {
    let groups = selector_groups(factors);
    if groups.is_empty() {
        return None;
    }
    let merge = |group: &[usize]| {
        let embeds: Vec<&Embed> = group
            .iter()
            .filter_map(|position| factors[*position].1.as_embed())
            .collect();
        let side = factors[group[0]].0;
        // The side of each embedding relative to the side of the first.
        let sides: Vec<Side> = group
            .iter()
            .map(|position| match factors[*position].0 == side {
                true => Side::Numerator,
                false => Side::Denominator,
            })
            .collect();
        let entries = entries_by_position(&embeds).map(|column| {
            let sided: Vec<(Side, &Node)> = sides.iter().copied().zip(column).collect();
            sided
                .iter()
                .map(|(side, entry)| rational(entry).map(|c| (*side, c)))
                .collect::<Option<Vec<_>>>()
                .and_then(constant_product)
                .map(constant)
                .unwrap_or_else(|| {
                    // The constant factors are first, as in [build_product].
                    let (constants, others): (Vec<_>, Vec<_>) =
                        sided.into_iter().partition(|(_, entry)| is_rational(entry));
                    raw_product(
                        constants
                            .into_iter()
                            .chain(others)
                            .map(|(side, entry)| (side, entry.clone())),
                    )
                })
        });
        (side, with_entries(embeds[0], entries))
    };
    Some(raw_product(merge_groups(factors, &groups, merge)))
}

/// Returns one embedding for an operation on two embeddings with the same
/// selector. Each entry is the operation on the two entries at the same
/// position. Only `pow`, `root`, `min`, `max` and `%` change. A sum and a
/// product change in [combine_sum] and [combine_product]. A comparison
/// does not change, because the result would be an embedding with boolean
/// entries.
fn combine_embedding_operands(b: &Binary) -> Option<Node> {
    use BinaryOp::*;
    if !matches!(b.op, Pow | Root | Min | Max | Rem) {
        return None;
    }
    let (lhs, rhs) = (b.lhs().as_embed()?, b.rhs().as_embed()?);
    (lhs.selector == rhs.selector).then(|| {
        with_entries(
            lhs,
            lhs.entries
                .iter()
                .zip(&rhs.entries)
                .map(|(l, r)| Binary::new(b.op, l.clone(), r.clone()).into()),
        )
    })
}

/// Returns the node for the results of an operation on each entry of a
/// constant embedding. Equal results are one constant, because the value
/// does not depend on the selector. Different numeric results are the
/// entries of an embedding with the selector of `embed`. Returns `None` for
/// different boolean results, because an embedding with boolean entries is
/// not a simpler expression.
fn embedding_of_results(embed: &Embed, results: Vec<TyValue>) -> Option<Node> {
    let is_uniform = results.windows(2).all(|pair| pair[0] == pair[1]);
    if is_uniform {
        return results.into_iter().next().map(Node::constant);
    }
    results
        .iter()
        .all(|result| matches!(result, TyValue::Rational(_)))
        .then(|| with_entries(embed, results.into_iter().map(Node::constant)))
}

/// Returns the result of an operation on a constant embedding and a
/// constant: `pow(a[Yes: 2, No: 3], 2)` is `a[Yes: 4, No: 9]`. The
/// operations are `pow`, `root`, `min`, `max`, `rem` and the comparisons.
/// The embedding can be the left operand or the right operand. A sum and a
/// product change in [combine_sum] and [combine_product].
///
/// Returns `None` if the operands are not a constant embedding and a
/// constant, or if the operation has no exact value for one of the
/// entries. The expression then stays, and its evaluation gives the error
/// for that entry only.
fn constant_embedding_operation(b: &Binary) -> Option<Node> {
    use BinaryOp::*;
    if !matches!(b.op, Pow | Root | Min | Max | Rem | Cmp(_)) {
        return None;
    }
    let value = |n: &Node| rational(n).map(TyValue::Rational);
    // Returns the exact result of the operation, or `None` if the
    // operation has an error or an approximate result. The evaluation
    // gives the nearest float for a root that is not rational. A root is
    // exact if the power of the root is the radicand.
    let exact = |lhs: TyValue, rhs: TyValue| {
        // An error means that the entry has no value. See the
        // documentation of the function.
        Binary::eval_op(&b.op, lhs.clone(), rhs.clone())
            .ok()
            .filter(|result| b.op != Root || Binary::eval_op(&Pow, result.clone(), rhs) == Ok(lhs))
    };
    let (embed, results) = match (as_constant_table(b.lhs()), as_constant_table(b.rhs())) {
        (Some(embed), None) => {
            let constant = value(b.rhs())?;
            let results = embed
                .entries
                .iter()
                .map(|entry| exact(value(entry)?, constant.clone()))
                .collect::<Option<Vec<_>>>()?;
            (embed, results)
        }
        (None, Some(embed)) => {
            let constant = value(b.lhs())?;
            let results = embed
                .entries
                .iter()
                .map(|entry| exact(constant.clone(), value(entry)?))
                .collect::<Option<Vec<_>>>()?;
            (embed, results)
        }
        _ => return None,
    };
    embedding_of_results(embed, results)
}

/// Returns the absolute value of a constant embedding:
/// `|a[Yes: -1, No: 3]|` is `a[Yes: 1, No: 3]`. Returns `None` if the node
/// is not the absolute value of a constant embedding. A negation changes in
/// [combine_sum]. The sine and the cosine do not change, because their
/// values are not exact.
fn constant_embedding_abs(u: &Unary) -> Option<Node> {
    if u.op != UnaryOp::Abs {
        return None;
    }
    let embed = as_constant_table(u.operand())?;
    let results = embed
        .entries
        .iter()
        .map(|entry| rational(entry).map(|value| TyValue::Rational(value.abs())))
        .collect::<Option<Vec<_>>>()?;
    embedding_of_results(embed, results)
}

/// A term of a sum, split for the combination of the terms that differ only
/// in a coefficient. The coefficient is a constant, or a constant and a
/// constant embedding.
struct TableProduct<'a> {
    /// The product of the sign of the term and of its constant factors.
    coefficient: BigRational,
    /// The constant embedding of the term that is a coefficient, and its
    /// position in the factors that are not constants.
    table: Option<(usize, &'a Embed)>,
    /// The factors that are not constants, without the embedding.
    others: Vec<(Side, &'a Node)>,
}

impl<'a> TableProduct<'a> {
    /// Splits a term of a sum. The coefficient embedding is the first
    /// constant embedding with the selector in the numerator of the term.
    /// Returns `None` if the term divides by the constant zero.
    fn new(sign: Sign, term: &'a Node, selector: &Var) -> Option<Self> {
        let factors = product_factors(term);
        let coefficient = constant_product(
            factors
                .iter()
                .filter_map(|(side, f)| rational(f).map(|c| (*side, c))),
        )?;
        let factors: Vec<(Side, &Node)> = factors
            .into_iter()
            .filter(|(_, f)| !is_rational(f))
            .collect();
        let table = factors
            .iter()
            .enumerate()
            .find_map(|(position, (side, f))| {
                (*side == Side::Numerator)
                    .then(|| as_constant_table(f))
                    .flatten()
                    .filter(|embed| embed.selector == *selector)
                    .map(|embed| (position, embed))
            });
        let others = factors
            .into_iter()
            .enumerate()
            .filter(|(position, _)| table.is_none_or(|(p, _)| p != *position))
            .map(|(_, factor)| factor)
            .collect();
        Some(Self {
            coefficient: match sign {
                Sign::Plus => coefficient,
                Sign::Minus => -coefficient,
            },
            table,
            others,
        })
    }

    /// Returns the value of the coefficient for each of `count` variants.
    fn values(&self, count: usize) -> Vec<BigRational> {
        match self.table {
            Some((_, embed)) => embed
                .entries
                .iter()
                .filter_map(rational)
                .map(|value| multiply(self.coefficient.clone(), value))
                .collect(),
            None => vec![self.coefficient.clone(); count],
        }
    }
}

/// Returns true if the term is a product with a constant embedding as a
/// factor in its numerator. The test does not allocate memory.
fn has_table_factor(term: &Node) -> bool {
    kind(term) == Some(Kind::Product)
        && any_product_factor(term, &mut |(side, f)| {
            side == Side::Numerator && as_constant_table(f).is_some()
        })
}

/// Returns true if the term `other` has each factor of the term `term` that
/// is not a constant and not the embedding `table`, and `term` has such a
/// factor. The terms combine in [merge_table_coefficients] only if the
/// result is true. The test does not allocate memory.
fn has_other_factors(term: &Node, table: &Embed, other: &Node) -> bool {
    let is_other =
        |f: &Node| !is_rational(f) && f.as_embed().is_none_or(|e| !std::ptr::eq(e, table));
    any_product_factor(term, &mut |(_, f)| is_other(f))
        && !any_product_factor(term, &mut |factor| {
            is_other(factor.1) && !any_product_factor(other, &mut |o| o == factor)
        })
}

/// Combines the terms of a sum that differ only in a coefficient, if one of
/// the coefficients is a constant embedding: `a[Yes: 1, No: 2] * x + 3x` is
/// `a[Yes: 4, No: 5] * x`. The embeddings of the terms must have the same
/// selector. The combined term has the position of the first of the terms.
/// A combined embedding with equal entries is a constant coefficient.
///
/// The function combines one group of terms. [combine_sum] calls it again
/// for the new sum. Returns `None` if no two terms combine.
fn merge_table_coefficients(terms: &[(Sign, &Node)], coefficients: Coefficients) -> Option<Node> {
    // Most sums have no product with a constant embedding. The test does
    // not allocate memory.
    if terms.len() < 2 || !terms.iter().any(|(_, t)| has_table_factor(t)) {
        return None;
    }
    // Each constant embedding in the numerator of a term can be the
    // coefficient of the term.
    fn tables(term: &Node) -> impl Iterator<Item = &Embed> {
        product_factors(term)
            .into_iter()
            .filter_map(|(side, f)| (side == Side::Numerator).then(|| as_constant_table(f))?)
    }
    let (embed, members) = terms
        .iter()
        .filter(|(_, t)| has_table_factor(t))
        .flat_map(|(sign, t)| tables(t).map(move |embed| (sign, t, embed)))
        // Most terms with a constant embedding have no term to combine
        // with. The test does not allocate memory.
        .filter(|(_, t, embed)| {
            terms
                .iter()
                .any(|(_, other)| !std::ptr::eq(*other, **t) && has_other_factors(t, embed, other))
        })
        .find_map(|(sign, t, embed)| {
            let anchor = TableProduct::new(*sign, t, &embed.selector)?;
            let members: Vec<(usize, TableProduct)> = terms
                .iter()
                .enumerate()
                .filter_map(|(position, (sign, t))| {
                    TableProduct::new(*sign, t, &embed.selector)
                        .filter(|member| same_factors(&member.others, &anchor.others))
                        .map(|member| (position, member))
                })
                .collect();
            // A term with no other factor is a constant or an embedding.
            // [merge_embeddings] combines those terms.
            (!anchor.others.is_empty() && members.len() > 1).then_some((embed, members))
        })?;

    let count = embed.entries.len();
    let values = members
        .iter()
        .map(|(_, member)| member.values(count))
        .reduce(|sum, values| {
            sum.into_iter()
                .zip(values)
                .map(|(a, b)| add(a, b))
                .collect()
        })?;
    // The first term with the embedding gives the order of the factors.
    let (table_position, others) = members
        .iter()
        .find_map(|(_, member)| member.table.map(|(position, _)| (position, &member.others)))?;
    let exponent = |side: Side| match side {
        Side::Numerator => BigInt::one(),
        Side::Denominator => -BigInt::one(),
    };
    let other_powers = || {
        others
            .iter()
            .map(|(side, f)| ((*f).clone(), exponent(*side)))
    };
    let is_uniform = values.windows(2).all(|pair| pair[0] == pair[1]);
    let combined = if is_uniform {
        // The coefficient does not depend on the selector, so it is a
        // constant. A term with the coefficient zero is not a term.
        values.into_iter().next().filter(|v| !v.is_zero()).map(|v| {
            (
                v.is_negative(),
                build_product(&v.abs(), other_powers().collect(), coefficients),
            )
        })
    } else {
        let powers = other_powers()
            .take(table_position)
            .chain(once((table(embed, values), BigInt::one())))
            .chain(other_powers().skip(table_position))
            .collect();
        Some((
            false,
            build_product(&BigRational::one(), powers, coefficients),
        ))
    };

    let first = members.first().map(|(position, _)| *position)?;
    let is_member = |position: usize| members.iter().any(|(p, _)| *p == position);
    let mut combined = combined;
    let rebuilt = terms
        .iter()
        .enumerate()
        .filter_map(|(position, (sign, t))| {
            if position == first {
                combined.take()
            } else if is_member(position) {
                None
            } else {
                Some((*sign == Sign::Minus, (*t).clone()))
            }
        });
    Some(build_sum(rebuilt))
}

/// Returns true if a term or a factor can move out of an embedding. A
/// constant does not move out, because the constants move into the
/// embeddings. A subexpression that contains `±` does not move, because
/// each `±` chooses its sign independently.
fn can_move_out(n: &Node) -> bool {
    !is_rational(n) && !is_bool(n) && !n.has_plus_or_minus()
}

/// Returns true if `f` is true for a term of the sum `n`, with its sign.
/// The terms are the terms of [sum_terms]. The function does not allocate
/// memory.
fn any_sum_term<'a>(n: &'a Node, f: &mut dyn FnMut((Sign, &'a Node)) -> bool) -> bool {
    fn any<'a>(n: &'a Node, sign: Sign, f: &mut dyn FnMut((Sign, &'a Node)) -> bool) -> bool {
        match n {
            Node::Binary(b) if b.op == BinaryOp::Add => {
                any(b.lhs(), sign, f) || any(b.rhs(), sign, f)
            }
            Node::Binary(b) if b.op == BinaryOp::Sub => {
                any(b.lhs(), sign, f) || any(b.rhs(), sign.flip(), f)
            }
            Node::Unary(u) if u.op == UnaryOp::Negate => any(u.operand(), sign.flip(), f),
            _ => f((sign, n)),
        }
    }
    any(n, Sign::Plus, f)
}

/// Returns true if `f` is true for a factor of the product `n`, with its
/// side. The factors are the factors of [product_factors]. The function
/// does not allocate memory.
fn any_product_factor<'a>(n: &'a Node, f: &mut dyn FnMut((Side, &'a Node)) -> bool) -> bool {
    fn any<'a>(n: &'a Node, side: Side, f: &mut dyn FnMut((Side, &'a Node)) -> bool) -> bool {
        match n {
            Node::Binary(b) if b.op == BinaryOp::Mul => {
                any(b.lhs(), side, f) || any(b.rhs(), side, f)
            }
            Node::Binary(b) if b.op == BinaryOp::Div => {
                any(b.lhs(), side, f) || any(b.rhs(), side.flip(), f)
            }
            _ => f((side, n)),
        }
    }
    any(n, Side::Numerator, f)
}

/// A test of an item of an entry of an embedding, with its sign or side.
/// `'f` is the lifetime of the test.
type ItemTest<'a, 'f, T> = dyn FnMut((T, &'a Node)) -> bool + 'f;

/// The two ways to get the items of an entry of an embedding: a list, and
/// a test of each item that does not allocate memory.
struct Items<'a, T> {
    /// Returns the items of an entry, such as [sum_terms].
    list: fn(&'a Node) -> Vec<(T, &'a Node)>,
    /// Returns true if the function is true for an item of an entry, such
    /// as [any_sum_term].
    any: for<'f> fn(&'a Node, &'f mut ItemTest<'a, 'f, T>) -> bool,
}

/// Splits the items of the entries of an embedding into the items that
/// each entry has and the other items of each entry. `entries` gives the
/// entries, in order. `items` gives the items of each entry, such as its
/// terms. An item is common if each entry has an equal item that
/// [can_move_out]. Returns `None` if no item is common.
#[allow(clippy::type_complexity)] // The pair of lists is the result of the split.
fn split_common<'a, T: Copy + PartialEq>(
    entries: impl Iterator<Item = &'a Node> + Clone,
    items: Items<'a, T>,
) -> Option<(Vec<(T, &'a Node)>, Vec<Vec<(T, &'a Node)>>)> {
    // [collect_like_terms] tries the split for each embedding in each pass,
    // and the split makes a list for each entry. Two tests that do not
    // allocate memory come first. An entry that is a constant has no item
    // that can move out, and most embeddings that a fit makes have a
    // constant entry. Then an item of the first entry must be in each
    // other entry.
    if entries.clone().any(|e| is_rational(e) || is_bool(e)) {
        return None;
    }
    let mut others = entries.clone();
    let first = others.next()?;
    let has_common = (items.any)(first, &mut |item| {
        can_move_out(item.1)
            && others
                .clone()
                .all(|other| (items.any)(other, &mut |o| o == item))
    });
    if !has_common {
        return None;
    }
    let mut entries = entries.map(items.list);
    let first = entries.next()?;
    let others: Vec<Vec<(T, &Node)>> = entries.collect();
    let (common, rest, others) = first.into_iter().fold(
        (Vec::new(), Vec::new(), others),
        |(mut common, mut rest, mut others), item| {
            let positions: Option<Vec<usize>> = can_move_out(item.1)
                .then(|| {
                    others
                        .iter()
                        .map(|other| other.iter().position(|o| *o == item))
                        .collect()
                })
                .flatten();
            match positions {
                Some(positions) => {
                    others
                        .iter_mut()
                        .zip(positions)
                        .for_each(|(other, position)| {
                            other.remove(position);
                        });
                    common.push(item);
                }
                None => rest.push(item),
            }
            (common, rest, others)
        },
    );
    (!common.is_empty()).then(|| (common, once(rest).chain(others).collect()))
}

/// Returns true if the entries of the embedding are boolean. A term or a
/// factor does not move out of a boolean embedding.
fn is_boolean(embed: &Embed) -> bool {
    embed.returns() == Some(Ty::Bool)
}

/// Moves the terms that each entry of an embedding has out of the
/// embedding: `a[Yes: t + 1, No: t + 3]` is `t + a[Yes: 1, No: 3]`.
/// Returns `None` if no term is common.
fn pull_common_terms(embed: &Embed) -> Option<Node> {
    let items = Items {
        list: sum_terms,
        any: any_sum_term,
    };
    let (common, rest) =
        split_common(embed.entries.iter(), items).filter(|_| !is_boolean(embed))?;
    let signed = |terms: Vec<(Sign, &Node)>| {
        terms
            .into_iter()
            .map(|(sign, t)| (sign == Sign::Minus, t.clone()))
            .collect::<Vec<_>>()
    };
    let inner = with_entries(
        embed,
        rest.into_iter().map(|terms| build_sum(signed(terms))),
    );
    Some(build_sum(
        signed(common).into_iter().chain(once((false, inner))),
    ))
}

/// Returns true if the entry is a negation, and the operand of the
/// negation. A negation of a negation is not a negation. An entry that is
/// not a negation is its own operand. A negated constant is a constant
/// entry, so it is also its own operand.
fn without_negation(entry: &Node) -> (bool, &Node) {
    match entry {
        Node::Unary(u) if u.op == UnaryOp::Negate && !is_rational(entry) => {
            let (negated, operand) = without_negation(u.operand());
            (!negated, operand)
        }
        _ => (false, entry),
    }
}

/// Moves the factors that each entry of an embedding has out of the
/// embedding: `a[Yes: 2t, No: 3t]` is `a[Yes: 2, No: 3] * t`. A negated
/// entry gives the factors of its operand, and the negation stays in the
/// entry: `a[Yes: t, No: -t]` is `a[Yes: 1, No: -1] * t`. Returns `None` if
/// no factor is common.
fn pull_common_factors(embed: &Embed) -> Option<Node> {
    let items = Items {
        list: product_factors,
        any: any_product_factor,
    };
    let operands = embed.entries.iter().map(|entry| without_negation(entry).1);
    let (common, rest) = split_common(operands, items).filter(|_| !is_boolean(embed))?;
    let owned = |factors: Vec<(Side, &Node)>| {
        factors
            .into_iter()
            .map(|(side, f)| (side, f.clone()))
            .collect::<Vec<_>>()
    };
    let inner = with_entries(
        embed,
        rest.into_iter()
            .zip(&embed.entries)
            .map(|(factors, entry)| {
                let product = raw_product(owned(factors));
                match (without_negation(entry).0, rational(&product)) {
                    (false, _) => product,
                    // An entry with no other factor is the constant -1.
                    (true, Some(value)) => constant(-value),
                    (true, None) => Unary::negate(product).into(),
                }
            }),
    );
    Some(raw_product(
        once((Side::Numerator, inner)).chain(owned(common)),
    ))
}

/// Returns the sum with its like terms combined, or `None` if the sum does
/// not change.
fn combine_sum(n: &Node, coefficients: Coefficients) -> Option<Node> {
    let terms = sum_terms(n);
    if terms.iter().any(|(_, t)| is_bool(t)) || terms.iter().all(|(_, t)| rational(t).is_some()) {
        return None;
    }
    // Add the constant terms to the constant embeddings first, then combine
    // the embeddings with the same selector. Then combine the like terms of
    // the new sum. In the other order, a constant embedding can merge with
    // an embedding that is not constant, and the constant terms then go to
    // an embedding with a different selector.
    if let Some(merged) = merge_embeddings(&terms) {
        return Some(combine_sum(&merged, coefficients).unwrap_or(merged));
    }
    if let Some(merged) = merge_sum_selectors(&terms) {
        return Some(combine_sum(&merged, coefficients).unwrap_or(merged));
    }
    if let Some(merged) = merge_table_coefficients(&terms, coefficients) {
        return Some(combine_sum(&merged, coefficients).unwrap_or(merged));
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
    // Multiply the constant factors into a constant embedding first, then
    // multiply the embeddings with the same selector. Then combine the like
    // factors of the new product. The order is the same as in
    // [combine_sum].
    if let Some(scaled) = scale_embedding(&factors) {
        return Some(combine_product(&scaled, coefficients).unwrap_or(scaled));
    }
    if let Some(merged) = merge_product_selectors(&factors) {
        return Some(combine_product(&merged, coefficients).unwrap_or(merged));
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

    /// Returns an embedding with the selector `a` and the two constant
    /// entries.
    fn yes_no(yes: i64, no: i64) -> Node {
        let ty = crate::EnumTy::new(["Yes", "No"]).unwrap();
        Embed::new("a", ty, [yes.into(), no.into()]).unwrap().into()
    }

    /// Checks that [collect_like_terms] changes `from` to `to`.
    #[track_caller]
    fn collects_to(from: &str, to: Node) {
        let mut n = Node::try_from(from).unwrap();
        assert!(collect_like_terms(&mut n), "`{from}` did not change");
        assert_eq!(n, to, "`{from}` became `{n}`");
    }

    #[test]
    fn constant_factors_multiply_into_a_constant_embedding() {
        collects_to("2 * a[Yes: 1, No: 3]", yes_no(2, 6));
        collects_to("a[Yes: 2, No: 6] / 2", yes_no(1, 3));
        collects_to("a[Yes: 1, No: 3] * x * 2", yes_no(2, 6) * Node::var("x"));
        collects_to(
            "(2x) / y * a[Yes: 1, No: 3]",
            Binary::div(Node::var("x") * yes_no(2, 6), Node::var("y")).into(),
        );
    }

    #[test]
    fn constant_terms_add_to_a_constant_embedding() {
        collects_to("a[Yes: 1, No: 3] + 1", yes_no(2, 4));
        collects_to("5 - a[Yes: 1, No: 3]", yes_no(4, 2));
        collects_to(
            "x - 1 + a[Yes: 1, No: 3] + 3",
            Node::var("x") + yes_no(3, 5),
        );
        collects_to("-a[Yes: 1, No: 3]", yes_no(-1, -3));
        collects_to("x - a[Yes: 1, No: 3]", Node::var("x") + yes_no(-1, -3));
    }

    #[test]
    fn large_offsets_of_an_embedding_cancel() {
        collects_to(
            "3x - 224700 + 2 * a[Yes: 112350, No: 112300] + y",
            Node::from(3) * Node::var("x") + yes_no(0, -100) + Node::var("y"),
        );
    }

    #[test]
    fn constant_embeddings_with_the_same_selector_add() {
        collects_to("a[Yes: 1, No: 3] + a[Yes: 4, No: 5]", yes_no(5, 8));
        collects_to("a[Yes: 1, No: 3] - 2 * a[Yes: 4, No: 6]", yes_no(-7, -9));
        collects_to(
            "a[Yes: 1, No: 3] + b[Yes: 1, No: 2] + 1 + a[Yes: 1, No: 1]",
            yes_no(3, 5) + Node::try_from("b[Yes: 1, No: 2]").unwrap(),
        );
    }

    #[test]
    fn embedding_with_equal_entries_is_a_constant_term() {
        collects("x + a[Yes: 1, No: 3] + a[Yes: 2, No: 0]", "x + 3");
        collects("a[Yes: 1, No: 3] - a[Yes: 3, No: 5] + x", "x - 2");
        collects(
            "a[Yes: 2, No: 2] + x + b[Yes: 1, No: 2]",
            "x + b[Yes: 3, No: 4]",
        );
        collects("a[Yes: 1, No: 3] - a[Yes: 1, No: 3] + x", "x");
    }

    #[test]
    fn embedding_that_takes_no_constant_does_not_change() {
        unchanged("a[Yes: 1, No: 3] + x");
        unchanged("a[Yes: 1, No: 3] * x");
        unchanged("a[Yes: 1, No: 3] + b[Yes: 1, No: 2]");
        unchanged("a[Yes: x, No: 3] + 1");
        unchanged("2 * a[Yes: x, No: 3]");
        unchanged("2 / a[Yes: 1, No: 3]");
        unchanged("a[Yes: true, No: false]");
    }

    /// Checks that repeated calls of [collect_like_terms] change `from` to
    /// `to`, and that the calls reach a fixed point after a few calls.
    #[track_caller]
    fn collects_fully(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        let calls = (0..=10).take_while(|_| collect_like_terms(&mut n)).count();
        assert!(
            calls <= 4,
            "`{from}` still changes after {calls} calls: `{n}`"
        );
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    #[test]
    fn embeddings_with_the_same_selector_add_entry_by_entry() {
        collects(
            "a[Yes: x, No: 1] + a[Yes: 2, No: y]",
            "a[Yes: x + 2, No: y + 1]",
        );
        collects(
            "a[Yes: x, No: 1] - a[Yes: 2, No: y]",
            "a[Yes: x - 2, No: -y + 1]",
        );
        collects_fully(
            "a[Yes: x, No: 1] + z + a[Yes: x, No: y]",
            "a[Yes: 2x, No: y + 1] + z",
        );
    }

    #[test]
    fn embeddings_with_the_same_selector_multiply_entry_by_entry() {
        collects_fully("a[Yes: x, No: 1] * a[Yes: 2, No: y]", "a[Yes: 2x, No: y]");
        collects_to("a[Yes: 6, No: 8] / a[Yes: 2, No: 4]", yes_no(3, 2));
        collects_to(
            "a[Yes: 2, No: 3] * x * a[Yes: 5, No: 7]",
            yes_no(10, 21) * Node::var("x"),
        );
    }

    #[test]
    fn other_operations_on_embeddings_with_the_same_selector_combine() {
        collects(
            "pow(a[Yes: x, No: 2], a[Yes: 2, No: 3])",
            "a[Yes: pow(x, 2), No: pow(2, 3)]",
        );
        collects(
            "min(a[Yes: x, No: 1], a[Yes: 0, No: y])",
            "a[Yes: min(x, 0), No: min(1, y)]",
        );
    }

    #[test]
    fn embeddings_with_different_selectors_do_not_combine() {
        unchanged("a[Yes: x, No: 1] + b[Yes: 2, No: y]");
        unchanged("a[Yes: x, No: 1] * b[Yes: 2, No: y]");
        unchanged("max(a[Yes: x, No: 1], b[Yes: 2, No: y])");
    }

    #[test]
    fn comparison_of_embeddings_does_not_change() {
        // The result would be an embedding with boolean entries.
        unchanged("a[Yes: x, No: 1] > a[Yes: 2, No: y]");
        unchanged("a[Yes: x, No: 1] == a[Yes: 2, No: y]");
    }

    #[test]
    fn common_term_moves_out_of_an_embedding() {
        collects("a[Yes: t + 1, No: t + 3]", "t + a[Yes: 1, No: 3]");
        collects("a[Yes: t, No: t + 3]", "t + a[Yes: 0, No: 3]");
        collects("a[Yes: 1 - t, No: 3 - t]", "-t + a[Yes: 1, No: 3]");
        collects("a[Yes: t + x + 1, No: x + t]", "t + x + a[Yes: 1, No: 0]");
    }

    #[test]
    fn common_term_moves_out_only_into_a_sum() {
        collects("x + a[Yes: t + 1, No: t + 3]", "x + (t + a[Yes: 1, No: 3])");
        let mut negated = Node::try_from("-a[Yes: t + 1, No: t + 3]").unwrap();
        assert!(collect_like_terms(&mut negated));
        assert_eq!(negated.to_string(), "-t + a[Yes: -1, No: -3]");
        unchanged("x * a[Yes: t + 1, No: t + 3]");
        unchanged("pow(a[Yes: t + 1, No: t + 3], 2)");
        unchanged("min(a[Yes: t + 1, No: t + 3], x)");
    }

    #[test]
    fn common_factor_moves_out_of_an_embedding() {
        collects_to("a[Yes: 2t, No: 3t]", yes_no(2, 3) * Node::var("t"));
        collects_to("a[Yes: t, No: 2t]", yes_no(1, 2) * Node::var("t"));
        collects_to(
            "a[Yes: 2 * t / u, No: 3 * t / u]",
            Binary::div(yes_no(2, 3) * Node::var("t"), Node::var("u")).into(),
        );
    }

    #[test]
    fn embedding_with_no_common_subexpression_does_not_change() {
        unchanged("a[Yes: t + 1, No: u + 3]");
        unchanged("a[Yes: 2t, No: 3u]");
        // A constant does not move out.
        unchanged("a[Yes: x + 1, No: y + 1]");
        unchanged("a[Yes: 2x, No: 2y]");
        // Each `±` chooses its sign independently.
        unchanged("a[Yes: (t ± 1) + x, No: (t ± 1) + y]");
        unchanged("a[Yes: x > 1, No: x > 2]");
    }

    #[test]
    fn common_factor_moves_out_of_a_negated_entry() {
        collects_to("a[Yes: t, No: -t]", yes_no(1, -1) * Node::var("t"));
        collects_to("a[Yes: -(2t), No: 3t]", yes_no(-2, 3) * Node::var("t"));
        collects_to("a[Yes: --t, No: -t]", yes_no(1, -1) * Node::var("t"));
        collects("a[Yes: -(t * u), No: t]", "a[Yes: -u, No: 1] * t");
        collects_to(
            "x + a[Yes: t, No: -t]",
            Node::var("x") + yes_no(1, -1) * Node::var("t"),
        );
        unchanged("a[Yes: -t, No: -u]");
        unchanged("a[Yes: t, No: -3]");
    }

    #[test]
    fn embedding_in_an_entry_with_the_same_selector_is_its_entry() {
        collects("a[Yes: a[Yes: x, No: y], No: z]", "a[Yes: x, No: z]");
        collects(
            "a[Yes: x + a[Yes: y, No: 3], No: a[Yes: 7, No: z]]",
            "a[Yes: x + y, No: z]",
        );
        collects(
            "a[Yes: a[Yes: a[Yes: x, No: 1], No: 2], No: 3] + w",
            "a[Yes: x, No: 3] + w",
        );
        // The embedding can be below another operation, a piecewise
        // function or an embedding with a different selector.
        collects(
            "a[Yes: {|a[Yes: x, No: 2]| if a[Yes: y, No: z] > 0; otherwise 3}, \
             No: b[On: a[Yes: 1, No: y], Off: 2]]",
            "a[Yes: {|x| if y > 0; otherwise 3}, No: b[On: y, Off: 2]]",
        );
    }

    #[test]
    fn embedding_outside_the_entries_does_not_select_an_entry() {
        unchanged("a[Yes: x, No: y] + pow(a[Yes: z, No: w], 2)");
        unchanged("a[Yes: b[On: x, Off: 2], No: b[On: 3, Off: y]]");
        unchanged("b[On: a[Yes: x, No: 2], Off: c[Yes: y, No: 3]]");
    }

    #[test]
    fn terms_with_a_constant_embedding_as_coefficient_combine() {
        let x = || Node::var("x");
        collects_to(
            "a[Yes: 1, No: 2] * x + a[Yes: 3, No: 4] * x",
            yes_no(4, 6) * x(),
        );
        collects_to("a[Yes: 1, No: 2] * x + 3x", yes_no(4, 5) * x());
        collects_to("x - a[Yes: 1, No: 2] * x", yes_no(0, -1) * x());
        collects_to(
            "x * a[Yes: 1, No: 2] * y + z + y * 2 * a[Yes: 0, No: 1] * x",
            x() * yes_no(1, 4) * Node::var("y") + Node::var("z"),
        );
        collects_to(
            "a[Yes: 1, No: 2] * x / y + (2x) / y",
            Binary::div(yes_no(3, 4) * x(), Node::var("y")).into(),
        );
        collects(
            "a[Yes: 1, No: 2] * x + a[Yes: 3, No: 4] * x + b[Yes: 1, No: 2] * x",
            "a[Yes: 4, No: 6] * x + b[Yes: 1, No: 2] * x",
        );
    }

    #[test]
    fn combined_coefficient_with_equal_entries_is_a_constant() {
        collects("a[Yes: 1, No: 2] * x + a[Yes: 2, No: 1] * x + y", "3x + y");
        collects("a[Yes: 1, No: 2] * x - x * a[Yes: 0, No: 1]", "x");
        collects("y + a[Yes: 1, No: 2] * x - a[Yes: 1, No: 2] * x", "y");
        collects("a[Yes: 1, No: 2] * x - x * a[Yes: 2, No: 3] + y", "-x + y");
        // The other embedding is the coefficient of the two terms.
        collects_fully(
            "a[Yes: 1, No: 2] * b[Yes: 1, No: 2] * x + a[Yes: 1, No: 2] * b[Yes: 3, No: 2] * x",
            "a[Yes: 4, No: 8] * x",
        );
    }

    #[test]
    fn terms_with_different_factors_or_selectors_do_not_combine() {
        unchanged("a[Yes: 1, No: 2] * x + a[Yes: 3, No: 4] * y");
        unchanged("a[Yes: 1, No: 2] * x + b[Yes: 3, No: 4] * x");
        unchanged("a[Yes: 1, No: 2] * x + a[Yes: 1, No: 5]");
        unchanged("a[Yes: 1, No: 2] * x + 3");
        unchanged("a[Yes: 1, No: 2] * x + x / a[Yes: 3, No: 4]");
        unchanged("a[Yes: 1, No: 2] * x + a[Yes: y, No: 4] * x");
        // Each `±` chooses its sign independently.
        unchanged("a[Yes: 1, No: 2] * (x ± 1) + 3 * (x ± 1)");
    }

    #[test]
    fn operation_on_a_constant_embedding_and_a_constant_is_one_embedding() {
        collects_to("pow(a[Yes: 2, No: 3], 2)", yes_no(4, 9));
        collects_to("pow(2, a[Yes: 2, No: 3])", yes_no(4, 8));
        collects_to("root(a[Yes: 4, No: 9], 2)", yes_no(2, 3));
        collects_to("min(a[Yes: 1, No: 3], 2)", yes_no(1, 2));
        collects_to("max(2, a[Yes: 1, No: 3])", yes_no(2, 3));
        collects_to("rem(a[Yes: 5, No: 7], 3)", yes_no(2, 1));
        collects_to("|a[Yes: -1, No: 3]|", yes_no(1, 3));
        collects_to("|a[Yes: -1, No: -3]| * x", yes_no(1, 3) * Node::var("x"));
        // Equal results do not depend on the selector.
        collects("max(a[Yes: 1, No: 3], 5)", "5");
        collects("|a[Yes: -2, No: 2]| + x", "2 + x");
    }

    #[test]
    fn comparison_of_a_constant_embedding_and_a_constant_with_one_result_is_decided() {
        collects("a[Yes: 1, No: 3] > 0", "true");
        collects("0 >= a[Yes: 1, No: 3]", "false");
        collects("a[Yes: 1, No: 3] == 2", "false");
        collects(
            "{x if a[Yes: 1, No: 3] > 0; otherwise y}",
            "{x if true; otherwise y}",
        );
        // The result would be an embedding with boolean entries.
        unchanged("a[Yes: 1, No: 3] > 2");
        unchanged("a[Yes: 1, No: 3] == 3");
    }

    #[test]
    fn operation_with_no_exact_value_for_an_entry_does_not_change() {
        // The division by zero stays an error for the variant `No` only.
        unchanged("pow(a[Yes: 2, No: 0], -1)");
        unchanged("rem(a[Yes: 5, No: 7], 0)");
        // The square root of 2 is not rational.
        unchanged("root(a[Yes: 4, No: 2], 2)");
        unchanged("pow(a[Yes: 4, No: 2], 1 / 2)");
        // The sine is not exact.
        unchanged("sin(a[Yes: 0, No: 1])");
        // An entry or the other operand is not a constant.
        unchanged("pow(a[Yes: x, No: 3], 2)");
        unchanged("max(a[Yes: 1, No: 3], x)");
        unchanged("|a[Yes: x, No: -3]|");
    }

    #[test]
    fn constant_term_goes_to_the_constant_embedding_before_the_selectors_merge() {
        let collected = |from: &str| {
            let mut n = Node::try_from(from).unwrap();
            (0..10).take_while(|_| collect_like_terms(&mut n)).count();
            n.to_string()
        };
        // The offset cancels the large entries of `a`. It does not go to `b`.
        // The parser gives a negation for `-99`, so the test compares text.
        assert_eq!(
            collected(
                "x - 224700 + 2 * a[Yes: 112350, No: 112300] + a[Yes: y, No: 1] + b[Yes: 1, No: 2]"
            ),
            "x + a[Yes: y, No: -99] + b[Yes: 1, No: 2]",
        );
        assert_eq!(
            collected("2 * a[Yes: 1, No: 3] * a[Yes: x, No: 1] * b[Yes: 1, No: 2]"),
            "a[Yes: 2x, No: 6] * b[Yes: 1, No: 2]",
        );
    }

    #[test]
    fn moved_term_and_constant_reach_a_fixed_point() {
        // The term moves out and the constant moves in.
        collects_fully("2 + a[Yes: t + 1, No: t + 3]", "t + a[Yes: 3, No: 5]");
        collects_fully("a[Yes: t + 1, No: t + 3] - 1", "t + a[Yes: 0, No: 2]");
        collects_fully("2 * a[Yes: 3t, No: t]", "a[Yes: 6, No: 2] * t");
        collects_fully(
            "a[Yes: t + 1, No: t + 3] + a[Yes: x, No: y]",
            "t + a[Yes: x + 1, No: y + 3]",
        );
        collects_fully(
            "a[Yes: 2t, No: 3t] * a[Yes: x, No: y] + 1",
            "a[Yes: 2x, No: 3y] * t + 1",
        );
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
    fn random_expressions_with_embeddings_keep_their_values() {
        use crate::testing::{Operators, difference, expressions};
        let parts = expressions(0xe3bd, 1600, 3, Operators::Polynomial);
        let mut changed = 0;
        for [a, b, c, d] in parts.as_chunks::<4>().0 {
            for source in [
                format!("s[Yes: {a}, No: s[Yes: {b}, No: {c}, Maybe: 1], Maybe: -({a})] + {d}"),
                format!(
                    "s[Yes: 2, No: -3, Maybe: 5] * ({a}) + ({a}) * 4 - ({b}) * s[Yes: 1, No: 0, Maybe: 2] + ({b})"
                ),
                format!(
                    "pow(s[Yes: 2, No: -3, Maybe: 5], 2) * ({c}) + max(s[Yes: 2, No: -3, Maybe: 5], 1) * ({d})"
                ),
                format!(
                    "s[Yes: ({a}) * ({b}), No: -(({b}) * ({a})), Maybe: -({a})] + |s[Yes: 2, No: -3, Maybe: 5]|"
                ),
            ] {
                let original = Node::try_from(source.as_str()).unwrap();
                let mut n = original.clone();
                let calls = (0..=10).take_while(|_| collect_like_terms(&mut n)).count();
                assert!(calls <= 10, "`{original}` still changes: `{n}`");
                assert_eq!(difference(&original, &n), None, "`{original}` became `{n}`");
                changed += usize::from(n != original);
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

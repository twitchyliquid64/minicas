//! Expansion of products of sums and of powers of sums.
//!
//! Expansion multiplies each term of a sum by each term of another sum:
//! `(a + b) * (c + d)` is `a * c + a * d + b * c + b * d`. The expanded form
//! shows the terms that cancel: `(x + 1) * (x - 1) - pow(x, 2) + 1` is zero.
//! Expansion is the inverse of factorisation, and the expanded form is
//! frequently larger. So [expand] is a separate operation, and
//! [cancel_by_expansion] keeps an expansion only if terms cancel.

use super::collect::{Kind, build_sum, constant, kind, rational};
use crate::TyValue;
use crate::ast::{
    Binary, BinaryOp, CmpOp, Node, Side, Sign, collect_like_terms, product_factors, sum_terms,
};
use num::{BigRational, Signed, ToPrimitive, Zero};

/// The limits of an expansion. An expansion can make an expression much
/// larger: `pow(a + b + c, 8)` has 45 terms. A product or a power over a
/// limit stays unchanged.
///
/// ```
/// # use minicas_core::ast::{ExpandLimits, Node, expand};
/// let limits = ExpandLimits { max_exponent: 2, ..ExpandLimits::default() };
/// let mut n = Node::try_from("pow(a + b, 3)").unwrap();
/// assert!(!expand(&mut n, &limits));
/// assert!(expand(&mut n, &ExpandLimits::default()));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExpandLimits {
    /// The largest exponent of a power of a sum that the expansion
    /// multiplies out. A power with a larger exponent is one factor.
    pub max_exponent: u32,
    /// The largest number of terms that one multiplication of two sums can
    /// make. The expansion counts the terms before it combines the like
    /// terms. If a multiplication is over the limit, the product that
    /// contains it stays unchanged.
    pub max_terms: usize,
}

impl Default for ExpandLimits {
    /// Returns the limits that `simplify` uses: an exponent of 4 and 256
    /// terms.
    fn default() -> Self {
        Self {
            max_exponent: 4,
            max_terms: 256,
        }
    }
}

/// A term of a sum. The flag is true if the sum subtracts the term.
type SignedTerm = (bool, Node);

/// Returns the terms of the sum, with a copy of each term.
fn signed_terms(n: &Node) -> Vec<SignedTerm> {
    sum_terms(n)
        .into_iter()
        .map(|(sign, term)| (sign == Sign::Minus, term.clone()))
        .collect()
}

/// Returns the product of two terms. The product of two constants is one
/// constant, because [collect_like_terms] does not fold a product of
/// constants. A constant is the left operand of the product, as the rules
/// expect.
fn multiply_terms(a: &Node, b: &Node) -> Node {
    match (rational(a), rational(b)) {
        (Some(a), Some(b)) => {
            let product: BigRational = a * b;
            let magnitude = constant(product.abs());
            build_sum([(product.is_negative(), magnitude)])
        }
        (None, Some(_)) => Binary::mul(b.clone(), a.clone()).into(),
        _ => Binary::mul(a.clone(), b.clone()).into(),
    }
}

/// Returns the terms of the product of two sums, with the like terms
/// combined. Returns `None` if the product has more terms than the limit.
fn multiply(a: &[SignedTerm], b: &[SignedTerm], limits: &ExpandLimits) -> Option<Vec<SignedTerm>> {
    let within_limit = a
        .len()
        .checked_mul(b.len())
        .is_some_and(|count| count <= limits.max_terms);
    if !within_limit {
        return None;
    }
    let products = a.iter().flat_map(|(a_negative, a_term)| {
        b.iter().map(move |(b_negative, b_term)| {
            (a_negative != b_negative, multiply_terms(a_term, b_term))
        })
    });
    let mut sum = build_sum(products);
    collect_like_terms(&mut sum);
    Some(signed_terms(&sum))
}

/// Returns the operand and the exponent of a power of a sum that the
/// expansion multiplies out: the operand has two or more terms, and the
/// exponent is a constant integer from 2 to the limit.
fn power_of_sum<'a>(factor: &'a Node, limits: &ExpandLimits) -> Option<(&'a Node, u32)> {
    let power = factor.as_binary().filter(|b| b.op == BinaryOp::Pow)?;
    let exponent = rational(power.rhs())
        .filter(|e| e.is_integer())
        .and_then(|e| e.to_integer().to_u32())
        .filter(|e| (2..=limits.max_exponent).contains(e))?;
    (sum_terms(power.lhs()).len() >= 2).then_some((power.lhs(), exponent))
}

/// Returns the terms of a factor of a product. A sum gives its terms. A
/// power of a sum gives the terms of the repeated product. Each other
/// factor is one term. Returns `None` if a product is over the limit.
fn factor_terms(factor: &Node, limits: &ExpandLimits) -> Option<Vec<SignedTerm>> {
    match power_of_sum(factor, limits) {
        Some((operand, exponent)) => {
            let terms = signed_terms(operand);
            (1..exponent).try_fold(terms.clone(), |product, _| {
                multiply(&product, &terms, limits)
            })
        }
        None if kind(factor) == Some(Kind::Sum) => Some(signed_terms(factor)),
        None => Some(vec![(false, factor.clone())]),
    }
}

/// Returns the product as a sum of products, or `None` if the product has
/// no sum to multiply out.
///
/// Only the factors of the numerator multiply. The denominator divides the
/// whole sum. A factor that contains `±` cannot be in more than one term,
/// because each copy chooses its sign independently. So a product with such
/// a factor in its numerator does not change.
fn expand_product(n: &Node, limits: &ExpandLimits) -> Option<Node> {
    let factors = product_factors(n);
    let (numerator, denominator): (Vec<_>, Vec<_>) = factors
        .into_iter()
        .partition(|(side, _)| *side == Side::Numerator);
    if numerator.iter().any(|(_, f)| f.has_plus_or_minus()) {
        return None;
    }
    let sums: Vec<Vec<SignedTerm>> = numerator
        .iter()
        .map(|(_, factor)| factor_terms(factor, limits))
        .collect::<Option<_>>()?;
    // A product has a sum to multiply out if it has a power of a sum, or
    // if it has a sum and a second factor.
    let has_power = numerator
        .iter()
        .any(|(_, factor)| power_of_sum(factor, limits).is_some());
    let has_sum = sums.iter().any(|terms| terms.len() >= 2);
    if !(has_power || has_sum && sums.len() >= 2) {
        return None;
    }
    let (first, rest) = sums.split_first()?;
    let product = rest.iter().try_fold(first.clone(), |product, terms| {
        multiply(&product, terms, limits)
    })?;
    // Keep the denominator as one product, so that a quotient has one
    // division after the expansion.
    let divisor = denominator
        .into_iter()
        .map(|(_, divisor)| divisor.clone())
        .reduce(|product, divisor| Binary::mul(product, divisor).into());
    let sum = build_sum(product);
    Some(match divisor {
        Some(divisor) => Binary::div(sum, divisor).into(),
        None => sum,
    })
}

/// Returns true if the product has a sum to multiply out: its numerator has
/// two or more factors, and one of them is a sum of two or more terms.
///
/// [expand_product] has more conditions, so it can return `None` for a
/// product that this function accepts.
fn product_has_sum(n: &Node) -> bool {
    let numerator: Vec<&Node> = product_factors(n)
        .into_iter()
        .filter(|(side, _)| *side == Side::Numerator)
        .map(|(_, factor)| factor)
        .collect();
    numerator.len() >= 2
        && numerator
            .iter()
            .any(|factor| kind(factor) == Some(Kind::Sum) && sum_terms(factor).len() >= 2)
}

/// Returns true if [expand] can change the expression: a node of `n` is a
/// power of a sum that the expansion multiplies out, or it is the root node
/// of a product that has a sum to multiply out. `parent` is the kind of the
/// parent node of `n`.
///
/// If the function returns false, [expand_recursive] does not change `n`.
/// The function does not copy a node, so a caller uses it to skip the copy
/// of an expression that cannot expand.
fn can_expand(n: &Node, parent: Option<Kind>, limits: &ExpandLimits) -> bool {
    let kind = kind(n);
    let is_product_root = kind == Some(Kind::Product) && parent != Some(Kind::Product);
    power_of_sum(n, limits).is_some()
        || is_product_root && product_has_sum(n)
        || n.children().any(|child| can_expand(child, kind, limits))
}

/// Expands the products in `n`. `parent` is the kind of the parent node
/// of `n`. Returns true if a product changed.
fn expand_recursive(n: &mut Node, parent: Option<Kind>, limits: &ExpandLimits) -> bool {
    let kind = kind(n);
    // Expand the subexpressions first, so that each sum factor of this
    // product is already a sum of products. Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| expand_recursive(child, kind, limits))
        .fold(false, |changed, child_changed| changed | child_changed);

    // An expanded product is a sum. Write the sum that contains it as one
    // sum with no inner sums: `x - (a * c + b * c)` is `x - a * c - b * c`.
    if children_changed && kind == Some(Kind::Sum) && parent != Some(Kind::Sum) {
        *n = build_sum(signed_terms(n));
    }

    // Only the root node of a product expands. A power of a sum is a
    // product with one factor.
    let is_product_root = kind == Some(Kind::Product) && parent != Some(Kind::Product);
    let expanded = (is_product_root || power_of_sum(n, limits).is_some())
        .then(|| expand_product(n, limits))
        .flatten();
    let changed = expanded.is_some();
    if let Some(expanded) = expanded {
        *n = expanded;
    }
    children_changed || changed
}

/// Multiplies out each product of sums and each power of a sum in the
/// expression, then combines the like terms. Returns true if the expression
/// changed.
///
/// A product multiplies each term of each sum in its numerator: `(a + b) *
/// (c + d)` is `a * c + a * d + b * c + b * d`. A power of a sum with a
/// constant integer exponent from 2 to [ExpandLimits::max_exponent] is a
/// repeated product: `pow(a + b, 2)` is `pow(a, 2) + 2 * a * b + pow(b, 2)`.
///
/// The function does not change:
///
/// - A denominator. `(a + b) / c` stays one quotient.
/// - A power with a negative exponent or an exponent that is not a
///   constant integer.
/// - A product with a factor that contains `±` in its numerator.
/// - A product or a power over a limit.
///
/// ```
/// # use minicas_core::ast::{ExpandLimits, Node, expand};
/// let limits = ExpandLimits::default();
///
/// let mut n = Node::try_from("(x + 1) * (x - 1)").unwrap();
/// assert!(expand(&mut n, &limits));
/// assert_eq!(n, Node::try_from("pow(x, 2) - 1").unwrap());
///
/// let mut n = Node::try_from("pow(a + b, 2)").unwrap();
/// assert!(expand(&mut n, &limits));
/// assert_eq!(n, Node::try_from("pow(a, 2) + 2 * a * b + pow(b, 2)").unwrap());
///
/// let mut n = Node::try_from("(a + b) / c").unwrap();
/// assert!(!expand(&mut n, &limits));
/// ```
pub fn expand(n: &mut Node, limits: &ExpandLimits) -> bool {
    if !can_expand(n, None, limits) {
        return false;
    }
    let original = n.clone();
    // The collection of like terms can make a new product of a sum: it
    // writes `(x + 1) / 0.5` as `2 * (x + 1)`. So expand again until the
    // expression does not change.
    let passes = (0..MAX_PASSES)
        .take_while(|_| {
            let expanded = expand_recursive(n, None, limits);
            if expanded {
                collect_like_terms(n);
            }
            expanded
        })
        .count();
    passes > 0 && *n != original
}

/// The largest number of passes of [expand] over the expression. Each pass
/// multiplies out each product, so a second pass is necessary only after
/// the collection of like terms makes a new product.
const MAX_PASSES: usize = 8;

/// Returns the number of nodes in the expression.
fn size(n: &Node) -> usize {
    n.iter().count()
}

/// Returns the expansion of the sum, if terms of the sum cancel: the
/// expansion has fewer terms than the sum, and it does not have more nodes.
///
/// Factorisation never gives a sum more terms. So factorisation cannot
/// change the result back to the original sum, and the two operations
/// cannot alternate.
fn smaller_expansion(n: &Node, limits: &ExpandLimits) -> Option<Node> {
    if !can_expand(n, None, limits) {
        return None;
    }
    let mut candidate = n.clone();
    let cancels = expand(&mut candidate, limits)
        && sum_terms(&candidate).len() < sum_terms(n).len()
        && size(&candidate) <= size(n);
    cancels.then_some(candidate)
}

/// Returns the value of the comparison, if the difference of its operands
/// expands to a number. For example, `(x + 1) * (x - 1) < pow(x, 2)` is
/// true, because the difference is -1.
fn decide_comparison(op: CmpOp, lhs: &Node, rhs: &Node, limits: &ExpandLimits) -> Option<bool> {
    // Without an expansion, the rules and the collection of like terms
    // already decide the comparison. Each operand is an operand of a
    // subtraction in the difference, so its parent is a sum.
    let sum = Some(Kind::Sum);
    if !(can_expand(lhs, sum, limits) || can_expand(rhs, sum, limits)) {
        return None;
    }
    let mut difference: Node = Binary::sub(lhs.clone(), rhs.clone()).into();
    if !expand(&mut difference, limits) {
        return None;
    }
    let difference = rational(&difference)?;
    Some(match op {
        CmpOp::Equals => difference.is_zero(),
        CmpOp::LessThan(false) => difference.is_negative(),
        CmpOp::LessThan(true) => !difference.is_positive(),
        CmpOp::GreaterThan(false) => difference.is_positive(),
        CmpOp::GreaterThan(true) => !difference.is_negative(),
    })
}

/// Replaces sums and comparisons in `n` with smaller expansions. `parent`
/// is the kind of the parent node of `n`. Returns true if `n` changed.
fn cancel_recursive(n: &mut Node, parent: Option<Kind>, limits: &ExpandLimits) -> bool {
    let kind = kind(n);
    // Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| cancel_recursive(child, kind, limits))
        .fold(false, |changed, child_changed| changed | child_changed);

    let comparison = n.as_binary().and_then(|b| match b.op {
        BinaryOp::Cmp(op) => decide_comparison(op, b.lhs(), b.rhs(), limits),
        _ => None,
    });
    // Only the root node of a sum expands. A node with a parent of the same
    // kind is an inner node of the same sum.
    let is_sum_root = kind == Some(Kind::Sum) && parent != Some(Kind::Sum);
    let replacement = match comparison {
        Some(value) => Some(Node::constant(TyValue::Bool(value))),
        None if is_sum_root => smaller_expansion(n, limits),
        None => None,
    };
    let changed = replacement.is_some();
    if let Some(replacement) = replacement {
        *n = replacement;
    }
    children_changed || changed
}

/// Replaces each sum in the expression with its expansion, if terms of the
/// sum cancel. Returns true if the expression changed.
///
/// Terms cancel if the expansion has fewer terms than the sum: `(x + 1) *
/// (x - 1) - pow(x, 2) + 1` is `0`. The expansion must also not have more
/// nodes than the sum. Each other sum stays unchanged, so the function
/// never makes the expression larger.
///
/// Factorisation never gives a sum more terms. So a caller can use this
/// function and [factor_common_factors](crate::ast::factor_common_factors)
/// in one loop: the two operations do not alternate.
///
/// The function also replaces a comparison with a boolean constant, if the
/// difference of its operands expands to a number: `pow(x + 1, 2) ==
/// pow(x, 2) + 2x + 1` is `true`.
///
/// The result can have a value where the original expression has no value,
/// because a term that cancels is not evaluated.
///
/// ```
/// # use minicas_core::ast::{ExpandLimits, Node, cancel_by_expansion};
/// let limits = ExpandLimits::default();
///
/// let mut n = Node::try_from("(x + 1) * (x - 1) - pow(x, 2) + 1").unwrap();
/// assert!(cancel_by_expansion(&mut n, &limits));
/// assert_eq!(n, Node::constant(0));
///
/// // The expansion `pow(x, 2) - 1 + y` does not have fewer terms.
/// let mut n = Node::try_from("(x + 1) * (x - 1) + y").unwrap();
/// assert!(!cancel_by_expansion(&mut n, &limits));
///
/// let mut n = Node::try_from("pow(x + 1, 2) == pow(x, 2) + 2x + 1").unwrap();
/// assert!(cancel_by_expansion(&mut n, &limits));
/// assert_eq!(n, Node::constant(true));
/// ```
pub fn cancel_by_expansion(n: &mut Node, limits: &ExpandLimits) -> bool {
    // If the expression cannot expand, no sum and no difference in it can
    // expand.
    if !can_expand(n, None, limits) {
        return false;
    }
    n.get_mut(std::iter::empty())
        .map(|n| cancel_recursive(n, None, limits))
        .expect("an empty path refers to the node itself")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checks that [expand] with the default limits changes `from` to `to`.
    #[track_caller]
    fn expands(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        assert!(
            can_expand(&n, None, &ExpandLimits::default()),
            "`{from}` can expand"
        );
        assert!(
            expand(&mut n, &ExpandLimits::default()),
            "`{from}` did not change"
        );
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    /// Checks that [expand] with the limits does not change `s`.
    #[track_caller]
    fn unchanged_with(s: &str, limits: &ExpandLimits) {
        let mut n = Node::try_from(s).unwrap();
        assert!(!expand(&mut n, limits), "`{s}` became `{n}`");
        assert_eq!(n, Node::try_from(s).unwrap());
    }

    /// Checks that [expand] with the default limits does not change `s`.
    #[track_caller]
    fn unchanged(s: &str) {
        unchanged_with(s, &ExpandLimits::default());
    }

    #[test]
    fn product_of_a_term_and_a_sum() {
        expands("(a + b) * c", "a * c + b * c");
        expands("c * (a + b)", "c * a + c * b");
        expands("(a - b) * c", "a * c - b * c");
        expands("2 * (x + 1)", "2x + 2");
        expands("2 * (x + 3)", "2x + 6");
        expands("-2 * (x - 3)", "-(2x) + 6");
        expands("x * (x + 1)", "pow(x, 2) + x");
    }

    #[test]
    fn product_of_sums() {
        expands("(a + b) * (c + d)", "a * c + a * d + b * c + b * d");
        expands("(x + 1) * (x - 1)", "pow(x, 2) - 1");
        expands("(x + 1) * (x + 2)", "pow(x, 2) + 3x + 2");
        expands(
            "(a + b) * (c + d) * e",
            "a * c * e + a * d * e + b * c * e + b * d * e",
        );
        expands(
            "(x + 1) * (x + 2) * (x + 3)",
            "pow(x, 3) + 6 * pow(x, 2) + 11x + 6",
        );
    }

    #[test]
    fn power_of_a_sum() {
        expands("pow(a + b, 2)", "pow(a, 2) + 2 * a * b + pow(b, 2)");
        expands("pow(a - b, 2)", "pow(a, 2) + pow(b, 2) - 2 * a * b");
        expands("pow(x + 1, 3)", "pow(x, 3) + 3 * pow(x, 2) + 3x + 1");
        expands("pow(x + 1, 2) * y", "pow(x, 2) * y + 2 * x * y + y");
    }

    #[test]
    fn negations_keep_the_sign() {
        expands("-(a + b) * c", "-(a * c) - b * c");
        expands("(a + b) * -c", "-(a * c) - b * c");
        expands("-((a + b) * c)", "-(a * c) - b * c");
        expands("x - (a + b) * c", "x - a * c - b * c");
    }

    #[test]
    fn nested_products_expand() {
        expands("((a + b) * c + d) * e", "a * c * e + b * c * e + d * e");
        expands("pow((a + b) * c, n)", "pow(a * c + b * c, n)");
        expands("pow((a + b) * c, 2) - pow(a * c + b * c, 2)", "0");
        expands("|(a + b) * c|", "|a * c + b * c|");
        expands(
            "{(a + b) * c if x > 0; otherwise 0}",
            "{a * c + b * c if x > 0; otherwise 0}",
        );
        expands("(a + b) * c < 0", "a * c + b * c < 0");
    }

    #[test]
    fn terms_that_cancel() {
        expands("(x + 1) * (x - 1) - pow(x, 2) + 1", "0");
        expands("(a + b) * c - a * c", "b * c");
        expands("pow(a + b, 2) - pow(a - b, 2)", "4 * a * b");
    }

    #[test]
    fn denominator_does_not_change() {
        unchanged("(a + b) / c");
        unchanged("a / (b + c)");
        unchanged("1 / ((a + b) * (c + d))");
        expands("(a + b) * c / d", "(a * c + b * c) / d");
        expands("(a + b) * c / (d + e)", "(a * c + b * c) / (d + e)");
    }

    #[test]
    fn other_powers_do_not_change() {
        unchanged("pow(a + b, -2)");
        unchanged("pow(a + b, n)");
        unchanged("pow(a + b, 1)");
        unchanged("pow(a + b, 0)");
        unchanged("pow(a * b, 2)");
        unchanged("pow(a, 2)");
        unchanged("pow(2, a + b)");
    }

    #[test]
    fn expressions_with_no_product_of_sums_do_not_change() {
        unchanged("a + b");
        unchanged("a * b");
        unchanged("a * -b");
        unchanged("x + x");
        unchanged("min(a + b, c) * d");
        unchanged("|a + b| * c");
    }

    #[test]
    fn factor_with_plus_or_minus_is_not_copied() {
        unchanged("(a ± b) * (c + d)");
        unchanged("(a + b) * (c ± d)");
        unchanged("pow(a ± b, 2)");
        unchanged("(a + b) * sqrt(c ± d)");
        // The denominator is in one place, so it can contain `±`.
        expands("(a + b) * c / (d ± e)", "(a * c + b * c) / (d ± e)");
    }

    #[test]
    fn power_over_the_exponent_limit_is_one_factor() {
        unchanged("pow(a + b, 5)");
        expands(
            "pow(a + b, 5) * (c + d)",
            "pow(a + b, 5) * c + pow(a + b, 5) * d",
        );
        let limits = ExpandLimits {
            max_exponent: 5,
            ..ExpandLimits::default()
        };
        let mut n = Node::try_from("pow(a + b, 5)").unwrap();
        assert!(expand(&mut n, &limits));
        assert_eq!(sum_terms(&n).len(), 6);
    }

    #[test]
    fn product_over_the_term_limit_does_not_change() {
        let limits = ExpandLimits {
            max_terms: 4,
            ..ExpandLimits::default()
        };
        unchanged_with("(a + b + c) * (d + e)", &limits);
        unchanged_with("pow(a + b + c, 2)", &limits);
        // The first multiplication is within the limit, and the second
        // multiplication is not. The whole product stays unchanged.
        unchanged_with("(a + b) * (c + d) * (e + f)", &limits);
        let mut n = Node::try_from("(a + b) * (c + d)").unwrap();
        assert!(expand(&mut n, &limits));
        // A product over the limit does not stop the expansion of another
        // product.
        let mut n = Node::try_from("(a + b + c) * (d + e) + (a + b) * c").unwrap();
        assert!(expand(&mut n, &limits));
        assert_eq!(
            n,
            Node::try_from("(a + b + c) * (d + e) + a * c + b * c").unwrap()
        );
    }

    #[test]
    fn products_of_constants_are_one_constant() {
        expands("(x + 2) * (y + 3)", "x * y + 3x + 2y + 6");
        expands("(x - 2) * 3", "3x - 6");
        expands("(x + 0.5) * 2", "2x + 1");
    }

    /// Checks that [cancel_by_expansion] changes `from` to `to`.
    #[track_caller]
    fn cancels(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        assert!(
            cancel_by_expansion(&mut n, &ExpandLimits::default()),
            "`{from}` did not change"
        );
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    /// Checks that [cancel_by_expansion] does not change `s`.
    #[track_caller]
    fn keeps(s: &str) {
        let mut n = Node::try_from(s).unwrap();
        assert!(
            !cancel_by_expansion(&mut n, &ExpandLimits::default()),
            "`{s}` became `{n}`"
        );
    }

    #[test]
    fn smaller_expansion_replaces_the_sum() {
        cancels("(x + 1) * (x - 1) - pow(x, 2) + 1", "0");
        cancels("(a + b) * c - a * c", "b * c");
        cancels("pow(a + b, 2) - pow(a - b, 2)", "4 * a * b");
        cancels("2 * (x + 1) - 2x", "2");
        cancels("pow(x + 1, 2) - pow(x, 2) - 1", "2x");
    }

    #[test]
    fn expansion_with_no_fewer_terms_does_not_replace_the_sum() {
        // Factorisation gives these forms. An expansion that has fewer
        // nodes but not fewer terms would alternate with factorisation.
        keeps("(x - 2) * (x + 2) + y");
        keeps("2 * (2x + 3y) * z + w");
        keeps("(x + 1) * (x - 1)");
        keeps("(x + 1) * (x - 1) + y");
        keeps("(a + b) * c + d");
        keeps("pow(a + b, 2) + c");
        keeps("2 * (x + 1) + y");
        keeps("a + b");
    }

    #[test]
    fn inner_sums_cancel() {
        cancels("|(a + b) * c - a * c|", "|b * c|");
        cancels("y * ((x + 1) * (x - 1) - pow(x, 2))", "y * -1");
        cancels(
            "{(a + b) * c - a * c if x > 0; otherwise 0}",
            "{b * c if x > 0; otherwise 0}",
        );
    }

    #[test]
    fn comparison_with_a_constant_difference_is_decided() {
        cancels("pow(x + 1, 2) == pow(x, 2) + 2x + 1", "true");
        cancels("pow(x + 1, 2) == pow(x, 2) + 2x", "false");
        cancels("(x + 1) * (x - 1) < pow(x, 2)", "true");
        cancels("(x + 1) * (x - 1) <= pow(x, 2) - 1", "true");
        cancels("(x + 1) * (x - 1) > pow(x, 2) - 1", "false");
        cancels("(x + 1) * (x - 1) >= pow(x, 2)", "false");
        cancels("pow(x, 2) > (x + 1) * (x - 1)", "true");
    }

    #[test]
    fn each_comparison_is_decided_for_each_sign_of_the_difference() {
        // The left operand minus `pow(x, 2)` is -1. The right operand makes
        // the difference negative, zero or positive.
        let cases = [
            ("==", [false, true, false]),
            ("<", [true, false, false]),
            ("<=", [true, true, false]),
            (">", [false, false, true]),
            (">=", [false, true, true]),
        ];
        let rights = ["pow(x, 2)", "pow(x, 2) - 1", "pow(x, 2) - 2"];
        for (op, expected) in cases {
            for (right, value) in rights.iter().zip(expected) {
                cancels(
                    &format!("(x + 1) * (x - 1) {op} {right}"),
                    &value.to_string(),
                );
            }
        }
    }

    #[test]
    fn comparison_with_another_difference_is_not_decided() {
        keeps("(x + 1) * (x - 1) < pow(x, 2) + y");
        keeps("(x + 1) * (x - 1) == y");
        // No expansion: the rules decide these comparisons.
        keeps("x == x");
        keeps("x + 1 < x + 2");
        keeps("1 < 2");
        keeps("(a < b) == (a < b)");
        keeps("(x ± 1) * (y + 1) == (x ± 1) * (y + 1)");
    }

    #[test]
    fn limits_apply_to_cancellation() {
        let limits = ExpandLimits {
            max_terms: 2,
            ..ExpandLimits::default()
        };
        let mut n = Node::try_from("(x + 1) * (x - 1) - pow(x, 2) + 1").unwrap();
        assert!(!cancel_by_expansion(&mut n, &limits));
    }

    #[test]
    fn random_expressions_keep_their_values_after_expansion() {
        use crate::testing::{Operators, difference, expressions};
        let limits = ExpandLimits::default();
        let mut changed = 0;
        for operators in [Operators::Polynomial, Operators::Exact] {
            for original in expressions(0xe8a0, 1000, 4, operators) {
                let mut n = original.clone();
                let reported = expand(&mut n, &limits);
                assert_eq!(reported, n != original, "`{original}` became `{n}`");
                assert_eq!(difference(&original, &n), None);
                changed += usize::from(reported);
            }
        }
        assert!(changed > 300, "only {changed} expressions changed");
    }

    #[test]
    fn expanded_random_expressions_do_not_change_again() {
        use crate::testing::{Operators, expressions};
        let limits = ExpandLimits::default();
        for original in expressions(0x1de0, 3000, 5, Operators::Polynomial) {
            let mut n = original.clone();
            expand(&mut n, &limits);
            let once = n.clone();
            assert!(
                !expand(&mut n, &limits),
                "`{original}`: `{once}` became `{n}`"
            );
        }
    }

    #[test]
    fn random_expressions_keep_their_values_with_small_limits() {
        use crate::testing::{Operators, difference, expressions};
        let limits = ExpandLimits {
            max_exponent: 2,
            max_terms: 6,
        };
        for original in expressions(0x11a1, 1000, 5, Operators::Polynomial) {
            let mut n = original.clone();
            expand(&mut n, &limits);
            assert_eq!(difference(&original, &n), None);
        }
    }

    #[test]
    fn random_expressions_keep_their_values_after_expansion_and_factorisation() {
        use crate::testing::{Operators, difference, expressions};
        let limits = ExpandLimits::default();
        for original in expressions(0xfa0e, 1000, 4, Operators::Polynomial) {
            let mut n = original.clone();
            expand(&mut n, &limits);
            crate::ast::factor_common_factors(&mut n);
            assert_eq!(difference(&original, &n), None);
        }
    }

    #[test]
    fn random_expressions_keep_their_values_after_cancellation() {
        use crate::testing::{Operators, Rng, comparison, difference, expressions};
        let limits = ExpandLimits::default();
        let mut rng = Rng(0xca9c);
        let comparisons = (0..500).map(|_| {
            let text = comparison(&mut rng, 3, Operators::Polynomial);
            Node::try_from(text.as_str()).unwrap()
        });
        let all: Vec<Node> = expressions(0xca9c, 1000, 4, Operators::Polynomial)
            .into_iter()
            .chain(expressions(0xca9d, 500, 4, Operators::Exact))
            .chain(comparisons)
            .collect();
        let mut changed = 0;
        for original in &all {
            let mut n = original.clone();
            let reported = cancel_by_expansion(&mut n, &limits);
            assert_eq!(reported, &n != original, "`{original}` became `{n}`");
            assert_eq!(difference(original, &n), None);
            assert!(size(&n) <= size(original), "`{original}` became `{n}`");
            changed += usize::from(reported);
        }
        assert!(changed > 20, "only {changed} expressions changed");
    }

    #[test]
    fn random_expression_minus_its_expansion_cancels() {
        use crate::testing::{Operators, difference, expressions};
        let limits = ExpandLimits::default();
        let mut cancelled = 0;
        for original in expressions(0x2e80, 1500, 3, Operators::Polynomial) {
            let mut expansion = original.clone();
            if !expand(&mut expansion, &limits) {
                continue;
            }
            let sum: Node = Binary::add(
                Binary::sub(original.clone(), expansion),
                Node::try_from("w").unwrap(),
            )
            .into();
            let mut n = sum.clone();
            let reported = cancel_by_expansion(&mut n, &limits);
            assert_eq!(reported, n != sum, "`{sum}` became `{n}`");
            assert_eq!(difference(&sum, &n), None);
            // The sum is `w`, unless the expression contains `±`.
            let is_w = n == Node::try_from("w").unwrap();
            assert!(is_w || sum.has_plus_or_minus(), "`{sum}` became `{n}`");
            cancelled += usize::from(is_w);
        }
        assert!(cancelled > 200, "only {cancelled} sums cancelled");
    }

    #[test]
    fn cancellation_and_factorisation_of_random_expressions_reach_a_fixed_point() {
        use crate::testing::{Operators, difference, expressions};
        let limits = ExpandLimits::default();
        for original in expressions(0xf19e, 3000, 5, Operators::Polynomial) {
            let mut n = original.clone();
            let calls = (0..=20)
                .take_while(|_| {
                    let collected = collect_like_terms(&mut n);
                    let cancelled = cancel_by_expansion(&mut n, &limits);
                    let factored = crate::ast::factor_common_factors(&mut n);
                    collected || cancelled || factored
                })
                .count();
            assert!(calls <= 20, "`{original}` still changes: `{n}`");
            assert_eq!(difference(&original, &n), None);
        }
    }
}

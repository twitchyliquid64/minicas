//! Factorisation of the common factors of the terms of a sum.
//!
//! Addition and multiplication are associative and commutative, so a
//! rewrite rule with a fixed shape cannot find the factor `x` in each term
//! of `a * x + x * b + c * x`. This module flattens a sum into terms and
//! each term into factors, finds the factors that the terms share, and
//! builds the result again.

use super::collect::{
    Coefficients, Kind, build_product, build_sum, constant_product, factor_powers, is_bool, kind,
    rational,
};
use crate::ast::{Node, Sign, product_factors, same_up_to_order, sum_terms};
use num::{BigInt, BigRational, Integer, One, Signed, Zero};

/// A term of a sum: a constant coefficient times integer powers of bases.
struct Term<'a> {
    /// The term as the sum has it, with its sign.
    original: (Sign, &'a Node),
    /// The constant coefficient. It is negative if the sum subtracts the
    /// term.
    coefficient: BigRational,
    /// The bases that are not constants, with their exponents. A base in a
    /// denominator has a negative exponent. No exponent is zero.
    powers: Vec<(&'a Node, BigInt)>,
}

impl<'a> Term<'a> {
    /// Splits a term of a sum into a coefficient and powers of bases.
    /// Returns `None` if the term divides by the constant zero.
    fn new(sign: Sign, term: &'a Node) -> Option<Self> {
        let factors = product_factors(term);
        let coefficient = constant_product(
            factors
                .iter()
                .filter_map(|(side, f)| rational(f).map(|c| (*side, c))),
        )?;
        let powers = factors
            .iter()
            .filter(|(_, f)| rational(f).is_none())
            .flat_map(|(side, factor)| factor_powers(*side, factor))
            .fold(
                Vec::<(&Node, BigInt)>::new(),
                |mut powers, (base, exponent)| {
                    match powers.iter_mut().find(|(b, _)| same_up_to_order(b, base)) {
                        Some((_, e)) => *e += exponent,
                        None => powers.push((base, exponent)),
                    }
                    powers
                },
            )
            .into_iter()
            .filter(|(_, e)| !e.is_zero())
            .collect();
        Some(Self {
            original: (sign, term),
            coefficient: match sign {
                Sign::Plus => coefficient,
                Sign::Minus => -coefficient,
            },
            powers,
        })
    }

    /// Returns the exponent of the base in the term, or `None` if the term
    /// does not have the base.
    fn exponent(&self, base: &Node) -> Option<&BigInt> {
        self.powers
            .iter()
            .find(|(b, _)| same_up_to_order(b, base))
            .map(|(_, e)| e)
    }
}

/// The factors that each term of a list of terms has.
struct Common<'a> {
    /// The common constant factor. It is negative if each term is negative.
    /// The remaining part of each term is then positive.
    content: BigRational,
    /// The common bases with their exponents.
    powers: Vec<(&'a Node, BigInt)>,
}

impl<'a> Common<'a> {
    /// Returns the common factors of the terms. The list must not be empty.
    ///
    /// A base is common if each term has it with exponents of one sign. The
    /// common exponent is the exponent that is nearest to zero. The common
    /// constant factor is the greatest common divisor of the numerators of
    /// the coefficients, divided by the greatest common divisor of their
    /// denominators.
    fn of(terms: &[&Term<'a>]) -> Self {
        let (first, rest) = terms
            .split_first()
            .expect("the caller gives at least one term");
        let powers = first
            .powers
            .iter()
            .filter_map(|(base, exponent)| {
                rest.iter()
                    .try_fold(exponent.clone(), |common, term| {
                        let exponent = term.exponent(base)?;
                        (exponent.is_positive() == common.is_positive()).then(|| {
                            if exponent.abs() < common.abs() {
                                exponent.clone()
                            } else {
                                common
                            }
                        })
                    })
                    .map(|common| (*base, common))
            })
            .collect();

        let gcd = |parts: &mut dyn Iterator<Item = &BigInt>| {
            parts.fold(BigInt::zero(), |acc, part| acc.gcd(part))
        };
        let numerator = gcd(&mut terms.iter().map(|t| t.coefficient.numer()));
        let denominator = gcd(&mut terms.iter().map(|t| t.coefficient.denom()));
        // A term with the coefficient zero makes the numerator zero only
        // if each coefficient is zero. Such a sum has no constant factor.
        let magnitude = if numerator.is_zero() {
            BigRational::one()
        } else {
            BigRational::new(numerator, denominator)
        };
        let content = if terms.iter().all(|t| t.coefficient.is_negative()) {
            -magnitude
        } else {
            magnitude
        };
        Self { content, powers }
    }

    /// Returns true if the terms have no common factor other than 1.
    fn is_trivial(&self) -> bool {
        self.content.is_one() && self.powers.is_empty()
    }

    /// Returns the product of the common factors and the sum of the
    /// remaining parts of the terms. The flag is true if the product is
    /// negative: the result is then the negation of the node.
    fn extract(self, terms: &[&Term<'a>]) -> (bool, Node) {
        let remaining: Vec<(bool, Node)> = terms
            .iter()
            .map(|term| {
                let coefficient = &term.coefficient / &self.content;
                let powers = term
                    .powers
                    .iter()
                    .map(|(base, exponent)| {
                        let common = self
                            .powers
                            .iter()
                            .find(|(b, _)| same_up_to_order(b, base))
                            .map_or_else(BigInt::zero, |(_, e)| e.clone());
                        ((*base).clone(), exponent - common)
                    })
                    .filter(|(_, e)| !e.is_zero())
                    .collect();
                (
                    coefficient.is_negative(),
                    build_product(&coefficient.abs(), powers, Coefficients::Split),
                )
            })
            .collect();
        // The positive terms are first, so that the sum does not start with
        // a negation: `c - a`, not `-a + c`.
        let (negative, positive): (Vec<_>, Vec<_>) =
            remaining.into_iter().partition(|(negative, _)| *negative);
        let sum = build_sum(positive.into_iter().chain(negative));
        let factors = std::iter::once((sum, BigInt::one()))
            .chain(self.powers.into_iter().map(|(b, e)| (b.clone(), e)))
            .collect();
        (
            self.content.is_negative(),
            build_product(&self.content.abs(), factors, Coefficients::Split),
        )
    }
}

/// Returns the base that the largest number of terms have with a positive
/// exponent, or `None` if no two terms share a base. With equal numbers, the
/// result is the first base in the sum.
fn most_shared_base<'a>(terms: &[Term<'a>]) -> Option<&'a Node> {
    let has = |term: &Term, base: &Node| term.exponent(base).is_some_and(Signed::is_positive);
    terms
        .iter()
        .flat_map(|term| term.powers.iter())
        .filter(|(_, exponent)| exponent.is_positive())
        .map(|(base, _)| (*base, terms.iter().filter(|t| has(t, base)).count()))
        .filter(|(_, count)| *count >= 2)
        // `max_by_key` returns the last maximum, so compare in reverse
        // order to get the first.
        .rev()
        .max_by_key(|(_, count)| *count)
        .map(|(base, _)| base)
}

/// Returns the sum with its common factors as factors of a product, or
/// `None` if the terms share no factor.
fn factor_sum(n: &Node) -> Option<Node> {
    let terms = sum_terms(n);
    let has_no_single_value = |t: &Node| is_bool(t) || t.has_plus_or_minus();
    if terms.len() < 2 || terms.iter().any(|(_, t)| has_no_single_value(t)) {
        return None;
    }
    let terms: Vec<Term> = terms
        .into_iter()
        .map(|(sign, t)| Term::new(sign, t))
        .collect::<Option<_>>()?;
    if terms.iter().all(|t| t.powers.is_empty()) {
        return None;
    }

    // A factor of each term becomes a factor of the whole sum.
    let all: Vec<&Term> = terms.iter().collect();
    let common = Common::of(&all);
    if !common.is_trivial() {
        return Some(build_sum([common.extract(&all)]));
    }

    // Otherwise, the terms that share a base become one term. The other
    // terms do not change.
    let base = most_shared_base(&terms)?;
    let in_group = |t: &Term| t.exponent(base).is_some_and(Signed::is_positive);
    let group: Vec<&Term> = terms.iter().filter(|t| in_group(t)).collect();
    let first_of_group = terms.iter().position(in_group)?;
    let grouped = Common::of(&group).extract(&group);
    let others = terms.iter().enumerate().filter_map(|(i, term)| {
        if i == first_of_group {
            Some(grouped.clone())
        } else if in_group(term) {
            None
        } else {
            let (sign, node) = term.original;
            Some((sign == Sign::Minus, node.clone()))
        }
    });
    Some(build_sum(others))
}

/// Factors the sums in `n`. `parent` is the kind of the parent node of
/// `n`. Returns true if `n` changed.
fn factor_recursive(n: &mut Node, parent: Option<Kind>) -> bool {
    let kind = kind(n);
    // Factor the subexpressions first. Do not stop at the first change.
    let children_changed = n
        .children_mut()
        .map(|child| factor_recursive(child, kind))
        .fold(false, |changed, child_changed| changed | child_changed);

    // Only the root node of a sum factors its terms. A node with a parent
    // of the same kind is an inner node of the same sum.
    let factored = match kind {
        Some(Kind::Sum) if kind != parent => factor_sum(n),
        _ => None,
    }
    .filter(|factored| factored != n);
    let changed = factored.is_some();
    if let Some(factored) = factored {
        *n = factored;
    }
    children_changed || changed
}

/// Writes the common factors of the terms of each sum in the expression as
/// factors of a product. Returns true if the expression changed.
///
/// A factor of each term of a sum becomes a factor of the sum: `a * x + x *
/// b` is `(a + b) * x`. The order and the grouping of the terms and of the
/// factors are not important. A power with a constant integer exponent is a
/// repeated factor, so `pow(x, 3) + x` is `(pow(x, 2) + 1) * x`. The
/// common divisor of the constant coefficients is also a factor: `2x + 4y`
/// is `2 * (x + 2y)`.
///
/// If no factor is in each term, the terms that share a factor become one
/// term: `a * x + b * y + c * x` is `(a + c) * x + b * y`. The function
/// uses the factor that the largest number of terms share.
///
/// A sum with a term that contains `±` does not change, because each `±`
/// chooses its sign independently. A sum with a term that divides by the
/// constant zero does not change.
///
/// ```
/// # use minicas_core::ast::{Node, factor_common_factors};
/// let mut n = Node::try_from("a * x * y + b * y * x").unwrap();
/// assert!(factor_common_factors(&mut n));
/// assert_eq!(n, Node::try_from("(a + b) * x * y").unwrap());
///
/// let mut n = Node::try_from("pow(x, 2) + x").unwrap();
/// assert!(factor_common_factors(&mut n));
/// assert_eq!(n, Node::try_from("(x + 1) * x").unwrap());
///
/// let mut n = Node::try_from("2x + 4y").unwrap();
/// assert!(factor_common_factors(&mut n));
/// assert_eq!(n, Node::try_from("2 * (x + 2y)").unwrap());
///
/// let mut n = Node::try_from("x + y").unwrap();
/// assert!(!factor_common_factors(&mut n));
/// ```
pub fn factor_common_factors(n: &mut Node) -> bool {
    n.get_mut(std::iter::empty())
        .map(|n| factor_recursive(n, None))
        .expect("an empty path refers to the node itself")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checks that [factor_common_factors] changes `from` to `to`.
    #[track_caller]
    fn factors(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        assert!(factor_common_factors(&mut n), "`{from}` did not change");
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    /// Checks that [factor_common_factors] does not change `s`.
    #[track_caller]
    fn unchanged(s: &str) {
        let mut n = Node::try_from(s).unwrap();
        assert!(!factor_common_factors(&mut n), "`{s}` became `{n}`");
    }

    #[test]
    fn factor_of_each_term_in_any_position() {
        factors("a * x + b * x", "(a + b) * x");
        factors("a * x + x * b + c * x", "(a + b + c) * x");
        factors("a * x * y + b * y * x", "(a + b) * x * y");
        factors("x * y * a + x * b", "(y * a + b) * x");
        factors("a * x - b * x", "(a - b) * x");
        factors("x - x * y", "(1 - y) * x");
    }

    #[test]
    fn powers_are_repeated_factors() {
        factors("pow(x, 2) + x", "(x + 1) * x");
        factors("pow(x, 2) + x * y", "(x + y) * x");
        factors("pow(x, 3) + pow(x, 2)", "(x + 1) * pow(x, 2)");
        factors("pow(x, 3) * y - pow(x, 2)", "(x * y - 1) * pow(x, 2)");
    }

    #[test]
    fn common_divisor_of_the_coefficients() {
        factors("2x + 4y", "2 * (x + 2y)");
        factors("4x + 6y", "2 * (2x + 3y)");
        factors("2x + 2", "2 * (x + 1)");
        factors("6 * x * y + 4x", "2 * (3y + 2) * x");
        unchanged("2x + 3y");
        unchanged("x + 2y");
    }

    #[test]
    fn common_denominators() {
        factors("x / 2 + y / 2", "(x + y) / 2");
        factors("a / y + b / y", "(a + b) / y");
        factors("a * x / y + b * x / y", "(a + b) * x / y");
        unchanged("x + y / 2");
        unchanged("x + 1 / x");
    }

    #[test]
    fn negative_terms_give_a_negation() {
        factors("-(a * x) - b * x", "-((a + b) * x)");
        unchanged("-(x + 3)");
    }

    #[test]
    fn terms_that_share_a_factor_become_one_term() {
        factors("a * x + b * y + c * x", "(a + c) * x + b * y");
        factors("y - a * x - c * x", "y - (a + c) * x");
        factors("x * y + x * z + y * z", "(y + z) * x + y * z");
        unchanged("a * x + b * y");
        unchanged("2x + 2y + z");
    }

    #[test]
    fn sums_without_a_single_value_do_not_change() {
        unchanged("(x ± 1) * a + (x ± 1) * b");
        unchanged("a * x / 0 + b * x / 0");
        unchanged("2 + 4");
    }

    #[test]
    fn inner_sums_are_factored() {
        factors("pow(a * x + b * x, 2)", "pow((a + b) * x, 2)");
        factors("(a * x + b * x) * y", "(a + b) * x * y");
    }

    #[test]
    fn powers_of_products_share_their_factors() {
        factors("pow(x * y, 2) + x", "(x * pow(y, 2) + 1) * x");
    }

    #[test]
    fn negative_exponents() {
        // The common exponent is the exponent that is nearest to zero.
        factors("pow(x, -1) + pow(x, -2)", "(1 + 1 / x) / x");
        factors("a / pow(x, 2) + b / x", "(a / x + b) / x");
        unchanged("x + pow(x, -1)");
    }

    #[test]
    fn rational_coefficients() {
        factors("x / 2 + y / 4", "(x + y / 2) / 2");
        factors("1.5 * x + 4.5 * y", "3 * (x + 3y) / 2");
        unchanged("x / 2 + y / 3");
    }

    #[test]
    fn zero_coefficients_do_not_divide_by_zero() {
        unchanged("0 * x + 0 * y");
        factors("0 * x + 2y + 4z", "2 * (0 * x + y + 2z)");
    }

    #[test]
    fn subtracted_groups_keep_their_sign() {
        factors("y - a * x + c * x", "y + (c - a) * x");
        factors("c * x - a * x - b * x", "(c - a - b) * x");
        factors("-(a * x) + c * x", "(c - a) * x");
        factors("-(a * x) + y - c * x", "-((a + c) * x) + y");
    }

    #[test]
    fn equal_bases_in_another_order_are_one_base() {
        factors("a * (x + y) + b * (y + x)", "(a + b) * (x + y)");
    }

    #[test]
    fn factors_in_comparisons_and_piecewise_functions() {
        factors("a * x + b * x < 0", "(a + b) * x < 0");
        factors(
            "{a * x + b * x if x > 0; otherwise 0}",
            "{(a + b) * x if x > 0; otherwise 0}",
        );
    }

    /// The largest number of calls that a random expression needs before it
    /// does not change. Each call that changes a sum makes a product, so
    /// the depth of the expression is a bound.
    const MAX_CALLS: usize = 10;

    #[test]
    fn random_expressions_keep_their_values() {
        use crate::testing::{Operators, difference, expressions};
        let mut changed = 0;
        for original in expressions(0xfac7, 5000, 4, Operators::Polynomial) {
            let mut n = original.clone();
            let reported = factor_common_factors(&mut n);
            assert_eq!(reported, n != original, "`{original}` became `{n}`");
            assert_eq!(difference(&original, &n), None);
            changed += usize::from(reported);
        }
        assert!(changed > 500, "only {changed} expressions changed");
    }

    #[test]
    fn random_expressions_reach_a_fixed_point() {
        use crate::testing::{Operators, difference, expressions};
        for original in expressions(0xf1ed, 3000, 5, Operators::Polynomial) {
            let mut n = original.clone();
            let calls = (0..=MAX_CALLS)
                .take_while(|_| factor_common_factors(&mut n))
                .count();
            assert!(calls <= MAX_CALLS, "`{original}` still changes: `{n}`");
            assert_eq!(difference(&original, &n), None);
        }
    }

    #[test]
    fn random_expressions_keep_their_values_with_collection_of_like_terms() {
        use crate::ast::collect_like_terms;
        use crate::testing::{Operators, difference, expressions};
        for original in expressions(0xc011, 3000, 4, Operators::Polynomial) {
            let mut n = original.clone();
            let calls = (0..=2 * MAX_CALLS)
                .take_while(|_| {
                    let collected = collect_like_terms(&mut n);
                    let factored = factor_common_factors(&mut n);
                    collected || factored
                })
                .count();
            assert!(calls <= 2 * MAX_CALLS, "`{original}` still changes: `{n}`");
            assert_eq!(difference(&original, &n), None);
        }
    }
}

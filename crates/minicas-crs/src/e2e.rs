//! Tests of [simplify] on whole expressions.
//!
//! Each test checks the result of [simplify]. Each test also checks by
//! evaluation that the result has the values of the original expression.

use crate::numeric::check_equivalent;
use crate::{RuleSet, simplify_with};
use minicas_core::ast::Node;

/// Checks that [simplify] with the rule set changes `from` to `to`.
#[track_caller]
fn check(rules: RuleSet, from: &str, to: &str) {
    let original = Node::try_from(from).unwrap();
    let mut n = original.clone();
    simplify_with(&mut n, rules).unwrap();
    assert_eq!(
        n,
        Node::try_from(to).unwrap(),
        "`{from}` simplifies to `{n}`, not `{to}`"
    );
    if let Err(e) = check_equivalent(&original, &n) {
        panic!("{e}");
    }
}

/// Checks that the simplification rules change `from` to `to`.
#[track_caller]
fn simplifies(from: &str, to: &str) {
    check(RuleSet::Default, from, to);
}

/// Checks that all rules change `from` to `to`.
#[track_caller]
fn simplifies_all(from: &str, to: &str) {
    check(RuleSet::All, from, to);
}

/// Checks that [expand] changes `from` to `to`.
#[track_caller]
fn expands(from: &str, to: &str) {
    let original = Node::try_from(from).unwrap();
    let mut n = original.clone();
    crate::expand(&mut n).unwrap();
    assert_eq!(
        n,
        Node::try_from(to).unwrap(),
        "`{from}` expands to `{n}`, not `{to}`"
    );
    if let Err(e) = check_equivalent(&original, &n) {
        panic!("{e}");
    }
}

mod expansion {
    use super::*;

    #[test]
    fn terms_of_a_product_cancel_with_other_terms() {
        simplifies("(x + 1) * (x - 1) - pow(x, 2) + 1", "0");
        simplifies("(a + b) * c - a * c", "b * c");
        simplifies("c * (a + b) - a * c - b * c", "0");
        simplifies("pow(a + b, 2) - pow(a - b, 2)", "4 * a * b");
        simplifies("pow(x + 1, 2) - pow(x, 2) - 1", "2x");
        simplifies("2 * (x + 1) - 2x", "2");
        simplifies("pow(x + 1, 3) - pow(x, 3) - 3 * pow(x, 2) - 3x - 1", "0");
        simplifies("(x + y) * (x - y) + pow(y, 2)", "pow(x, 2)");
    }

    #[test]
    fn terms_cancel_with_all_rules() {
        simplifies_all("(x + 1) * (x - 1) - pow(x, 2) + 1", "0");
        simplifies_all("(a + b) * c - a * c", "b * c");
        simplifies_all("pow(a + b, 2) - pow(a - b, 2)", "4b * a");
        simplifies_all("(x + y) * (x - y) + pow(y, 2)", "pow(x, 2)");
    }

    #[test]
    fn terms_cancel_inside_other_expressions() {
        simplifies("|(a + b) * c - a * c|", "|b| * |c|");
        simplifies("((x + 1) * (x - 1) - pow(x, 2) + 1) * y", "0");
        simplifies("y / ((x + 1) * (x - 1) - pow(x, 2) + 2)", "y");
        simplifies("max((a + b) * c - a * c, b * c)", "b * c");
    }

    #[test]
    fn rules_change_the_entries_of_an_embedding() {
        simplifies("s[Yes: x + x, No: 3] * 1", "s[Yes: 2x, No: 3]");
        simplifies(
            "s[Yes: (a + b) * c - a * c, No: y / y]",
            "s[Yes: b * c, No: 1]",
        );
        simplifies("s[Yes: x, No: y] - s[Yes: x, No: y]", "0");
    }

    #[test]
    fn embeddings_with_the_same_selector_combine() {
        simplifies("s[Yes: x, No: 1] * s[Yes: 2, No: y]", "s[Yes: 2x, No: y]");
        simplifies(
            "s[Yes: x, No: 1] + s[Yes: x, No: y] + z",
            "s[Yes: 2x, No: y + 1] + z",
        );
        simplifies(
            "pow(s[Yes: x, No: 2], s[Yes: 2, No: 3])",
            "s[Yes: pow(x, 2), No: pow(2, 3)]",
        );
        simplifies("s[Yes: x, No: 1] - s[Yes: x, No: 1]", "0");
        simplifies(
            "s[Yes: x, No: 1] > s[Yes: 2, No: y]",
            "s[Yes: x, No: 1] > s[Yes: 2, No: y]",
        );
    }

    #[test]
    fn common_subexpression_moves_out_of_an_embedding() {
        simplifies("s[Yes: t + 1, No: t + 3]", "t + s[Yes: 1, No: 3]");
        simplifies("s[Yes: 2t, No: 3t]", "s[Yes: 2, No: 3] * t");
        simplifies("2 + s[Yes: t + 1, No: t + 3]", "t + s[Yes: 3, No: 5]");
        simplifies(
            "s[Yes: 2t + 2, No: 3t + 2] + s[Yes: x, No: y]",
            "s[Yes: 2t + 2 + x, No: 3t + 2 + y]",
        );
    }

    #[test]
    fn simplify_reaches_a_fixed_point_with_embeddings() {
        for source in [
            "2 + s[Yes: t + 1, No: t + 3]",
            "s[Yes: 2t, No: 3t] * s[Yes: x, No: y] + 1",
            "s[Yes: t + 1, No: t + 3] - s[Yes: 1, No: t] + 3 * s[Yes: t, No: 2]",
            "pow(s[Yes: t + 1, No: t], 2) * s[Yes: 2, No: 3] - s[Yes: 1, No: 0]",
        ] {
            let mut once = Node::try_from(source).unwrap();
            crate::simplify(&mut once).unwrap();
            let mut twice = once.clone();
            crate::simplify(&mut twice).unwrap();
            assert_eq!(
                once, twice,
                "`{source}` simplifies to `{once}`, then to `{twice}`"
            );
        }
    }

    #[test]
    fn constants_combine_with_a_constant_embedding() {
        simplifies(
            "x - 5 + 2 * s[Yes: 3, No: 4] + y",
            "x + s[Yes: 1, No: 3] + y",
        );
        simplifies("s[Yes: 1, No: 2] + s[Yes: 2, No: 1] + x", "x + 3");
        simplifies("s[Yes: x, No: 2] + 1", "s[Yes: x, No: 2] + 1");
    }

    #[test]
    fn embedding_in_an_entry_with_the_same_selector_is_its_entry() {
        simplifies("s[Yes: s[Yes: x, No: y], No: z]", "s[Yes: x, No: z]");
        simplifies(
            "s[Yes: x * s[Yes: 2, No: 3], No: s[Yes: 7, No: y + y]]",
            "s[Yes: 2x, No: 2y]",
        );
    }

    #[test]
    fn terms_with_a_constant_embedding_as_coefficient_combine() {
        simplifies(
            "s[Yes: 1, No: 2] * x + y + s[Yes: 3, No: 4] * x",
            "s[Yes: 4, No: 6] * x + y",
        );
        simplifies("s[Yes: 1, No: 2] * x + 3x", "s[Yes: 4, No: 5] * x");
        simplifies("s[Yes: 1, No: 2] * x + s[Yes: 2, No: 1] * x", "3x");
        simplifies(
            "s[Yes: 1, No: 2] * x + t[Yes: 3, No: 4] * x",
            "s[Yes: 1, No: 2] * x + t[Yes: 3, No: 4] * x",
        );
    }

    #[test]
    fn operation_on_a_constant_embedding_and_a_constant_is_one_embedding() {
        simplifies("pow(s[Yes: 2, No: 3], 2) * x", "s[Yes: 4, No: 9] * x");
        simplifies("|s[Yes: 1, No: 3] - 2| + x", "x + 1");
        simplifies("max(s[Yes: 1, No: 3], 2) + 1", "s[Yes: 3, No: 4]");
        simplifies("{x if s[Yes: 1, No: 3] > 0; otherwise y}", "x");
        simplifies("s[Yes: 1, No: 3] > 2", "s[Yes: 1, No: 3] > 2");
        simplifies("root(s[Yes: 4, No: 2], 2)", "root(s[Yes: 4, No: 2], 2)");
    }

    #[test]
    fn common_factor_moves_out_of_a_negated_entry() {
        simplifies(
            "s[Yes: t * u, No: -(t * u)] + s[Yes: 0, No: 2] * u * t",
            "t * u",
        );
    }

    #[test]
    fn simplify_reaches_a_fixed_point_with_constant_embeddings() {
        for source in [
            "s[Yes: 1, No: 2] * x + 3x - s[Yes: t, No: -t] * x",
            "pow(s[Yes: 2, No: 3], 2) * x + s[Yes: x, No: s[Yes: 1, No: -x]]",
            "s[Yes: 1, No: 2] * (x + 1) + 2 * (x + 1) - s[Yes: 3, No: 4] * x",
            "|s[Yes: -1, No: 3]| * x * y + y * min(s[Yes: 1, No: 3], 2) * x",
        ] {
            let mut once = Node::try_from(source).unwrap();
            crate::simplify(&mut once).unwrap();
            let mut twice = once.clone();
            crate::simplify(&mut twice).unwrap();
            assert_eq!(
                once, twice,
                "`{source}` simplifies to `{once}`, then to `{twice}`"
            );
            let mut all = Node::try_from(source).unwrap();
            crate::simplify_with(&mut all, crate::RuleSet::All).unwrap();
        }
    }

    #[test]
    fn operand_with_plus_or_minus_is_not_copied() {
        // Each copy of `a ± b` chooses its sign independently, so a result
        // with two copies has more values.
        simplifies_all("pow(a ± b, 2) - pow(c, 2)", "pow(a ± b, 2) - pow(c, 2)");
        simplifies("(a ± b) * (c + d) - c", "(a ± b) * (c + d) - c");
        expands("(a ± b) * (c + d) - c", "(a ± b) * (c + d) - c");
    }

    #[test]
    fn product_stays_if_no_terms_cancel() {
        simplifies("(x + 1) * (x - 1)", "(x + 1) * (x - 1)");
        simplifies("(x + 1) * (x - 1) + y", "(x + 1) * (x - 1) + y");
        simplifies("(a + b) * c + d", "(a + b) * c + d");
        simplifies("pow(a + b, 2) + c", "pow(a + b, 2) + c");
        simplifies_all("(a + b) * c + d", "(a + b) * c + d");
        simplifies_all("a * c + b * c + d", "(a + b) * c + d");
    }

    #[test]
    fn comparison_of_equal_polynomials_is_decided() {
        simplifies("pow(x + 1, 2) == pow(x, 2) + 2x + 1", "true");
        simplifies("(x + 1) * (x - 1) == pow(x, 2) - 1", "true");
        simplifies("(x + 1) * (x - 1) == pow(x, 2)", "false");
        simplifies("(x + 1) * (x - 1) < pow(x, 2)", "true");
        simplifies("(x + 1) * (x - 1) >= pow(x, 2)", "false");
        simplifies(
            "{a if pow(x + 1, 2) == pow(x, 2) + 2x + 1; otherwise b}",
            "a",
        );
    }

    #[test]
    fn large_expansion_is_not_attempted() {
        simplifies("pow(x + 1, 9) - pow(x + 1, 9)", "0");
        simplifies("pow(x + 1, 9) - pow(x, 9)", "pow(x + 1, 9) - pow(x, 9)");
    }

    #[test]
    fn expand_multiplies_out_each_product() {
        expands("(x + 1) * (x - 1)", "pow(x, 2) - 1");
        expands("(a + b) * c", "a * c + b * c");
        expands("(a + b) * (c + d)", "a * c + a * d + b * c + b * d");
        expands("pow(a + b, 2)", "pow(a, 2) + 2 * a * b + pow(b, 2)");
        expands("pow(x + 1, 3)", "pow(x, 3) + 3 * pow(x, 2) + 3x + 1");
        expands("2 * (x + 3)", "2x + 6");
        expands("x * (x + 1) * (x + 2)", "pow(x, 3) + 3 * pow(x, 2) + 2x");
        expands("min((a + b) * c, d)", "min(a * c + b * c, d)");
    }

    #[test]
    fn expand_also_simplifies() {
        expands("(x + 1) * (x - 1) - pow(x, 2) + 1", "0");
        expands("(a + b) * 1 * c + 0", "a * c + b * c");
        expands("x + x", "2x");
    }

    #[test]
    fn expand_keeps_quotients_and_other_powers() {
        expands("(a + b) / c", "(a + b) / c");
        expands("a / (b + c)", "a / (b + c)");
        expands("pow(a + b, n)", "pow(a + b, n)");
        expands("pow(a + b, 9)", "pow(a + b, 9)");
        expands("(a ± b) * (c + d)", "(a ± b) * (c + d)");
    }
}

mod identities {
    use super::*;

    #[test]
    fn multiplication_by_one_in_either_order() {
        simplifies("1 * x", "x");
        simplifies("x * 1", "x");
        simplifies("(1 * x) * 1", "x");
    }

    #[test]
    fn multiplication_by_zero_in_either_order() {
        simplifies("0 * x", "0");
        simplifies("x * 0", "0");
        simplifies("(x + y) * 0", "0");
    }

    #[test]
    fn addition_of_zero_in_either_order() {
        simplifies("0 + x", "x");
        simplifies("x + 0", "x");
    }

    #[test]
    fn addition_with_one_negation_is_subtraction() {
        simplifies("a + (-b)", "a - b");
        simplifies("-a + b", "b - a");
    }

    #[test]
    fn coefficients_combine_in_either_order() {
        simplifies_all("2 * 3x", "6x");
        simplifies_all("3x * 2", "6x");
    }

    #[test]
    fn constants_are_not_folded() {
        simplifies("1 + 1", "1 + 1");
        simplifies("2 * 3", "2 * 3");
    }
}

mod negation {
    use super::*;

    #[test]
    fn negation_moves_out_of_a_product() {
        simplifies("(-a) * b", "-(a * b)");
        simplifies("a * (-b)", "-(a * b)");
        simplifies("(-a) * (-b)", "a * b");
        simplifies("x * -1", "-x");
        simplifies("-1 * x", "-x");
    }

    #[test]
    fn negation_moves_out_of_a_quotient() {
        simplifies("(-a) / b", "-(a / b)");
        simplifies("a / (-b)", "-(a / b)");
        simplifies("(-a) / (-b)", "a / b");
        simplifies("a / -1", "-a");
    }

    #[test]
    fn negation_of_difference_reverses_it() {
        simplifies("-(a - b)", "b - a");
        simplifies("-(-(a - b))", "a - b");
    }

    #[test]
    fn subtraction_of_negations() {
        simplifies("(-a) - (-b)", "b - a");
        simplifies("(-a) - b", "-(a + b)");
        simplifies("a - (-b)", "a + b");
    }

    #[test]
    fn negations_of_negations_cancel() {
        simplifies("---a", "-a");
        simplifies("----a", "a");
        simplifies("-0", "0");
    }

    #[test]
    fn plus_or_minus_ignores_negation() {
        simplifies("a ± (-b)", "a ± b");
    }

    #[test]
    fn negative_coefficient_moves_out() {
        simplifies_all("-2 * 3x", "-(6x)");
        simplifies_all("3x * -2", "-(6x)");
    }
}

mod like_terms {
    use super::*;

    #[test]
    fn term_and_multiple_combine() {
        simplifies("x + 3x", "4x");
        simplifies("3x + x", "4x");
        simplifies("x + x + x", "3x");
        simplifies("3x + x + x", "5x");
        simplifies("2x + 3x", "5x");
    }

    #[test]
    fn differences_of_like_terms_combine() {
        simplifies("3x - x", "2x");
        simplifies("x - 3x", "-(2x)");
        simplifies("5x - 2x", "3x");
        simplifies("2x - 5x", "-(3x)");
        simplifies("3x - 3x", "0");
        simplifies("5x -- 2x", "7x");
        simplifies("x - 2x", "-x");
    }

    #[test]
    fn like_terms_in_compound_terms_combine() {
        simplifies("2 * (a + b) + (a + b)", "3 * (a + b)");
        simplifies("x * y + x * y", "2 * (x * y)");
    }

    #[test]
    fn like_terms_that_are_not_adjacent_combine() {
        simplifies("x + y + x", "2x + y");
        simplifies("x + y - x", "y");
        simplifies("a + b + c - b - a", "c");
        simplifies("3x + y - x + 2y", "2x + 3y");
        simplifies("x - 3x + y", "y - 2x");
        simplifies("x - y - x + y", "0");
        simplifies("x + 2 + y + 3", "x + y + 5");
        simplifies("2 * x * y + z - y * x", "x * y + z");
        simplifies("x / 2 + y + x / 2", "x + y");
    }

    #[test]
    fn like_factors_that_are_not_adjacent_combine() {
        simplifies("x * y * x", "pow(x, 2) * y");
        simplifies("x * y / x", "y");
        simplifies("2x * y * 3x", "6 * pow(x, 2) * y");
        simplifies("x * y * pow(x, 2) * y", "pow(x, 3) * pow(y, 2)");
        simplifies("x / (y * pow(x, 3))", "1 / (pow(x, 2) * y)");
    }

    #[test]
    fn like_terms_combine_after_other_rules() {
        simplifies("x + (y - -x)", "2x + y");
        simplifies("x * y + y * x * 0 + x * y", "2 * (x * y)");
        simplifies("pow(x, 2) + y + x * x", "2 * pow(x, 2) + y");
    }

    #[test]
    fn constant_offsets_combine() {
        simplifies("x + 2 + 3", "x + 5");
        simplifies("2 + x + 3", "x + 5");
        simplifies("x + 2 - 5", "x - 3");
        simplifies("x - 2 - 3", "x - 5");
        simplifies("x - 5 + 2", "x - 3");
        simplifies("x - 2 + 2", "x");
        simplifies("x + 2 - 2", "x");
    }

    #[test]
    fn constant_minus_term_combines_with_offsets() {
        simplifies("5 - x + 2", "7 - x");
        simplifies("5 - x - 2", "3 - x");
        simplifies("2 - x - 5", "-(x + 3)");
        simplifies("5 - (x + 2)", "3 - x");
        simplifies("5 - (x - 2)", "7 - x");
    }

    #[test]
    fn terms_cancel_in_sums_and_differences() {
        simplifies("(a + b) - a", "b");
        simplifies("(a + b) - b", "a");
        simplifies("(a - b) + b", "a");
        simplifies("b + (a - b)", "a");
        simplifies("a - (a + b)", "-b");
        simplifies("a - (b + a)", "-b");
        simplifies("a - (a - b)", "b");
        simplifies("(a - b) - a", "-b");
    }
}

mod factoring {
    use super::*;

    #[test]
    fn common_factor_in_any_position() {
        simplifies_all("a * x * y + b * y * x", "(a + b) * x * y");
        simplifies_all("a * x + x * b + c * x", "(a + b + c) * x");
        simplifies_all("a * x + b * y + c * x", "(a + c) * x + b * y");
    }

    #[test]
    fn powers_share_their_base() {
        simplifies_all("pow(x, 2) + x", "(x + 1) * x");
        simplifies_all("pow(x, 2) + x * y", "(x + y) * x");
        simplifies_all("pow(x, 3) + pow(x, 2)", "(x + 1) * pow(x, 2)");
    }

    #[test]
    fn common_divisor_of_coefficients() {
        simplifies_all("2x + 4y", "2 * (x + 2y)");
        simplifies_all("4x + 6y", "2 * (2x + 3y)");
        simplifies_all("(2x + 4y) / 2", "x + 2y");
        simplifies_all("2x + 3y", "2x + 3y");
    }

    #[test]
    fn squares() {
        simplifies_all("pow(a, 2) - pow(b, 2)", "(a - b) * (a + b)");
        simplifies_all("pow(x, 2) - 4", "(x - 2) * (x + 2)");
        simplifies_all("pow(x, 2) - 2", "pow(x, 2) - 2");
        simplifies_all("pow(a, 2) + 2 * a * b + pow(b, 2)", "pow(a + b, 2)");
        simplifies_all("pow(a, 2) - 2 * a * b + pow(b, 2)", "pow(a - b, 2)");
    }

    #[test]
    fn new_factoring_is_not_in_the_default_set() {
        simplifies("pow(x, 2) + x", "pow(x, 2) + x");
        simplifies("2x + 4y", "2x + 4y");
        simplifies("pow(a, 2) - pow(b, 2)", "pow(a, 2) - pow(b, 2)");
    }

    #[test]
    fn common_operand_in_the_same_position() {
        simplifies_all("a*x + b*x", "(a + b) * x");
        simplifies_all("x*a + x*b", "(a + b) * x");
        simplifies_all("a*x - b*x", "(a - b) * x");
    }

    #[test]
    fn common_operand_in_different_positions() {
        simplifies_all("a*x + x*b", "(a + b) * x");
        simplifies_all("x*a + b*x", "(b + a) * x");
        simplifies_all("a*x - x*b", "(a - b) * x");
        simplifies_all("x*a - b*x", "(a - b) * x");
    }

    #[test]
    fn product_and_its_operand() {
        simplifies_all("y*x + x", "(y + 1) * x");
        simplifies_all("x + x*y", "(y + 1) * x");
        simplifies_all("y*x - x", "(y - 1) * x");
        simplifies_all("x - y*x", "(1 - y) * x");
        simplifies_all("x - x*y", "(1 - y) * x");
    }

    #[test]
    fn factoring_is_not_in_the_default_set() {
        simplifies("a*x + b*x", "a * x + b * x");
        simplifies("y*x + x", "y * x + x");
    }
}

mod powers {
    use super::*;

    #[test]
    fn power_of_power_with_variable_exponents() {
        simplifies("pow(pow(x, m), n)", "pow(x, m * n)");
    }

    #[test]
    fn powers_of_products_cancel_with_their_factors() {
        simplifies("pow(x * y, 2) / x", "x * pow(y, 2)");
        simplifies("pow(x / y, 2) * y", "pow(x, 2) / y");
        simplifies("pow(x * y, 2) * z", "pow(x * y, 2) * z");
    }

    #[test]
    fn products_of_a_term_become_powers() {
        simplifies("x * x", "pow(x, 2)");
        simplifies("x * x * x", "pow(x, 3)");
        simplifies("x * pow(x, 2)", "pow(x, 3)");
        simplifies("pow(x, 2) * x", "pow(x, 3)");
        simplifies("pow(x, 2) * pow(x, 3)", "pow(x, 5)");
        simplifies("pow(x, 2) * pow(x, 2)", "pow(x, 4)");
    }

    #[test]
    fn quotients_of_powers_combine() {
        simplifies("pow(x, 5) / pow(x, 2)", "pow(x, 3)");
        simplifies("pow(x, 2) / x", "x");
        simplifies("pow(x, 3) / pow(x, 3)", "1");
        simplifies("x / pow(x, 3)", "1 / pow(x, 2)");
        simplifies("pow(x, 2) / pow(x, 5)", "1 / pow(x, 3)");
    }

    #[test]
    fn negative_exponents_become_reciprocals() {
        simplifies("pow(a, -1)", "1 / a");
        simplifies("pow(a, -2)", "1 / pow(a, 2)");
        simplifies("x * pow(x, -1)", "1");
    }

    #[test]
    fn power_of_power() {
        simplifies("pow(pow(x, 2), 3)", "pow(x, 6)");
        simplifies("pow(pow(x, -1), -1)", "x");
    }

    #[test]
    fn powers_of_zero_and_one() {
        simplifies("pow(1, n)", "1");
        simplifies("pow(0, 3)", "0");
        simplifies("pow(x, 0)", "1");
        simplifies("pow(x, 1)", "x");
    }

    #[test]
    fn powers_of_negations() {
        simplifies("pow(-x, 2)", "pow(x, 2)");
        simplifies("pow(-x, 3)", "-pow(x, 3)");
        simplifies("(-x) * (-x)", "pow(x, 2)");
        simplifies("pow(-x, n)", "pow(-x, n)");
    }

    #[test]
    fn power_of_product_with_coefficient() {
        simplifies("pow(2x, 2)", "4 * pow(x, 2)");
        simplifies("pow(3x, 3)", "27 * pow(x, 3)");
    }

    #[test]
    fn coefficients_of_like_products_multiply() {
        simplifies_all("5x * 2x", "10 * pow(x, 2)");
        simplifies_all("(x * 4) * 3x", "12 * pow(x, 2)");
    }
}

mod fractions {
    use super::*;

    #[test]
    fn quotient_with_zero_numerator_or_equal_operands() {
        simplifies("0 / x", "0");
        simplifies("x / x", "1");
    }

    #[test]
    fn reversed_differences_and_sums() {
        simplifies("(a - b) / (b - a)", "-1");
        simplifies("(a + b) / (b + a)", "1");
    }

    #[test]
    fn constant_numerators_with_common_denominator_add() {
        simplifies("1 / x + 1 / x", "2 / x");
        simplifies("3 / x - 1 / x", "2 / x");
        simplifies("1 / x - 3 / x", "-(2 / x)");
    }

    #[test]
    fn reciprocal_of_reciprocal() {
        simplifies("1 / (1 / a)", "a");
        simplifies("1 / (1 / (x + 1))", "x + 1");
    }

    #[test]
    fn nested_quotients_become_one_quotient() {
        simplifies("(a / b) / c", "a / (b * c)");
        simplifies("a / (b / c)", "(a * c) / b");
        simplifies("(a / b) / (c / d)", "(d * a) / (b * c)");
    }

    #[test]
    fn products_with_quotients_become_one_quotient() {
        simplifies("a * (b / c)", "(a * b) / c");
        simplifies("(b / c) * a", "(a * b) / c");
        simplifies("x * (1 / y)", "x / y");
        simplifies("(a / b) * (c / d)", "(c * a) / (b * d)");
    }

    #[test]
    fn constant_coefficients_stay_outside_of_quotients() {
        simplifies("(2x) / y", "2 * (x / y)");
        simplifies("2 * (x / y)", "2 * (x / y)");
        simplifies("x * (2 / y)", "2 * (x / y)");
        simplifies("3 * (x / 2)", "3 * (x / 2)");
        simplifies("(3x) / 3", "x");
        simplifies("pow(2x, 3) / x", "8 * pow(x, 2)");
    }

    #[test]
    fn constant_coefficients_reduce() {
        simplifies("(6x) / 3", "2x");
        simplifies("(6x) / 4", "(3x) / 2");
        simplifies("(2x) / 4", "x / 2");
        simplifies("(2x) / 3", "(2x) / 3");
        simplifies("(4 * (x / y)) / 6", "2 * (x / (3 * y))");
    }

    #[test]
    fn quotients_with_common_denominator_combine() {
        simplifies("a / c + b / c", "(a + b) / c");
        simplifies("a / c - b / c", "(a - b) / c");
        simplifies("x / 3 + (2x) / 3", "x");
        simplifies("x / y - x / y", "0");
    }

    #[test]
    fn common_factors_cancel() {
        simplifies("(a * b) / a", "b");
        simplifies("(b * a) / a", "b");
        simplifies("a * (b / a)", "b");
        simplifies("(b / a) * a", "b");
        simplifies("a / (a * b)", "1 / b");
        simplifies("(2x) / x", "2");
        simplifies("x / (2x)", "1 / 2");
        simplifies("(x * y) / (x * y)", "1");
    }

    #[test]
    fn quotient_with_zero_or_one() {
        simplifies("0 / a", "0");
        simplifies("a / 1", "a");
    }
}

mod abs {
    use super::*;

    #[test]
    fn absolute_value_of_expression_with_proven_sign() {
        simplifies("||x| + |y||", "|x| + |y|");
        simplifies("|pow(x, 2) + 1|", "pow(x, 2) + 1");
        simplifies("|min(|x|, |y|)|", "min(|x|, |y|)");
        simplifies("||x| - |y||", "||x| - |y||");
    }

    #[test]
    fn absolute_values_of_reversed_differences_are_equal() {
        simplifies("|x - y| - |y - x|", "0");
    }

    #[test]
    fn absolute_value_of_product_and_quotient() {
        simplifies("|x * y|", "|x| * |y|");
        simplifies("|2x|", "2 * |x|");
        simplifies("|-2x|", "2 * |x|");
        simplifies("|x / y|", "|x| / |y|");
    }

    #[test]
    fn absolute_value_of_value_that_is_not_negative() {
        simplifies("|3|", "3");
        simplifies("|-3|", "3");
        simplifies("|pow(x, 2)|", "pow(x, 2)");
        simplifies("|sqrt(x)|", "sqrt(x)");
        simplifies("|x|", "|x|");
        simplifies("|pow(x, 3)|", "|pow(x, 3)|");
    }

    #[test]
    fn even_power_of_absolute_value() {
        simplifies("pow(|x|, 2)", "pow(x, 2)");
        simplifies("|x| * |x|", "pow(x, 2)");
        simplifies("pow(|x|, 3)", "pow(|x|, 3)");
    }

    #[test]
    fn nested_absolute_values_and_negations() {
        simplifies("||x||", "|x|");
        simplifies("|-x|", "|x|");
        simplifies("|-|x||", "|x|");
    }

    #[test]
    fn square_root_of_square() {
        simplifies("sqrt(pow(x, 2))", "|x|");
        simplifies("sqrt(x * x)", "|x|");
        simplifies("root(pow(x, 3), 3)", "x");
    }
}

mod roots {
    use super::*;

    #[test]
    fn root_of_power_with_a_multiple_of_the_index() {
        simplifies("sqrt(pow(x, 4))", "pow(x, 2)");
        simplifies("sqrt(pow(x, 6))", "pow(|x|, 3)");
        simplifies("root(pow(x, 6), 3)", "pow(x, 2)");
        simplifies("root(pow(x, 4), 3)", "root(pow(x, 4), 3)");
    }

    #[test]
    fn power_of_root_with_a_multiple_of_the_index() {
        simplifies("pow(sqrt(x), 4)", "pow(x, 2)");
        simplifies("pow(root(x, 3), 6)", "pow(x, 2)");
        simplifies("pow(sqrt(x), 3)", "pow(sqrt(x), 3)");
    }

    #[test]
    fn odd_root_of_negation() {
        simplifies("root(-x, 3)", "-root(x, 3)");
        simplifies("sqrt(-x)", "sqrt(-x)");
    }

    #[test]
    fn term_and_its_square_root() {
        simplifies("x / sqrt(x)", "sqrt(x)");
        simplifies("sqrt(x) / x", "1 / sqrt(x)");
    }

    #[test]
    fn roots_of_products() {
        simplifies("sqrt(4 * pow(x, 2))", "2 * |x|");
        simplifies("sqrt(pow(x, 2) * pow(y, 2))", "|x| * |y|");
        simplifies("sqrt(pow(x, 2) / pow(y, 2))", "|x| / |y|");
        simplifies("sqrt(pow(x, 2) * pow(y, 4))", "|x| * pow(y, 2)");
        simplifies("sqrt(2x)", "sqrt(2x)");
        simplifies("sqrt(x * y)", "sqrt(x * y)");
    }

    #[test]
    fn root_identities() {
        simplifies("root(x, 1)", "x");
        simplifies("sqrt(1)", "1");
        simplifies("sqrt(0)", "0");
        simplifies("root(0, 3)", "0");
    }

    #[test]
    fn power_of_root_is_operand() {
        simplifies("pow(sqrt(x), 2)", "x");
        simplifies("sqrt(x) * sqrt(x)", "x");
        simplifies("pow(root(x, 3), 3)", "x");
    }

    #[test]
    fn root_of_root_is_one_root() {
        simplifies("sqrt(sqrt(x))", "root(x, 4)");
        simplifies("root(sqrt(x), 3)", "root(x, 6)");
    }

    #[test]
    fn root_of_power_with_same_index() {
        simplifies("root(pow(x, 4), 4)", "|x|");
        simplifies("root(pow(x, 5), 5)", "x");
        simplifies("root(pow(x, n), n)", "root(pow(x, n), n)");
    }
}

mod min_max {
    use super::*;

    #[test]
    fn negation_moves_out_of_minimum_and_maximum() {
        simplifies("max(-a, -b)", "-min(a, b)");
        simplifies("min(-a, -b)", "-max(a, b)");
        simplifies("-max(-a, -b)", "min(a, b)");
    }

    #[test]
    fn difference_and_product_of_minimum_and_maximum() {
        simplifies("max(a, b) - min(a, b)", "|a - b|");
        simplifies("max(a, b) - min(b, a)", "|a - b|");
        simplifies("min(a, b) - max(a, b)", "-|a - b|");
        simplifies("min(a, b) * max(a, b)", "a * b");
        simplifies("max(b, a) * min(a, b)", "a * b");
        simplifies("max(x, 0) - min(x, 0)", "|x|");
    }

    #[test]
    fn common_operand_moves_out_of_minimum_and_maximum() {
        simplifies("max(a + c, b + c)", "max(a, b) + c");
        simplifies("min(c + a, b + c)", "min(b, a) + c");
        simplifies("max(a - c, b - c)", "max(a, b) - c");
        simplifies("max(x + 1, y + 1)", "max(x, y) + 1");
        simplifies("max(2a, 2b)", "2 * max(a, b)");
        simplifies("min(-2a, -2b)", "-(2 * max(a, b))");
        simplifies("max(c * a, c * b)", "max(c * a, c * b)");
    }

    #[test]
    fn operands_in_another_order_are_equal() {
        simplifies("max(a, b) - max(b, a)", "0");
        simplifies("max(max(a, b), max(b, a))", "max(a, b)");
    }

    #[test]
    fn minimum_and_maximum_of_a_term_and_itself() {
        simplifies("max(a, a)", "a");
        simplifies("min(x + 1, x + 1)", "x + 1");
    }

    #[test]
    fn absorption() {
        simplifies("max(a, min(a, b))", "a");
        simplifies("max(min(b, a), a)", "a");
        simplifies("min(a, max(a, b))", "a");
        simplifies("min(max(b, a), a)", "a");
    }

    #[test]
    fn nested_duplicates() {
        simplifies("max(max(a, b), a)", "max(a, b)");
        simplifies("max(b, max(a, b))", "max(a, b)");
        simplifies("min(min(a, b), b)", "min(a, b)");
        simplifies("min(a, min(a, b))", "min(a, b)");
        simplifies("max(max(a, b), c)", "max(max(a, b), c)");
    }

    #[test]
    fn term_and_its_negation() {
        simplifies("max(x, -x)", "|x|");
        simplifies("min(-x, x)", "-|x|");
    }

    #[test]
    fn sum_of_minimum_and_maximum() {
        simplifies("min(a, b) + max(a, b)", "a + b");
        simplifies("max(b, a) + min(a, b)", "a + b");
    }
}

mod comparisons {
    use super::*;

    #[test]
    fn negation_compared_with_zero() {
        simplifies("-x < 0", "0 < x");
        simplifies("0 < -x", "x < 0");
        simplifies("-x <= 0", "0 <= x");
    }

    #[test]
    fn sum_compared_with_its_operand() {
        simplifies("x + c < c", "x < 0");
        simplifies("c + x >= c", "x >= 0");
        simplifies("c < x + c", "0 < x");
        simplifies("c == c + x", "0 == x");
        simplifies("x < x + 1", "true");
    }

    #[test]
    fn positive_coefficient_or_denominator() {
        simplifies("2x < 0", "x < 0");
        simplifies("0 < 2x", "0 < x");
        simplifies("-2x < 0", "0 < x");
        simplifies("x / 2 < y / 2", "x < y");
        simplifies("x / 2 < 0", "x < 0");
        simplifies("x / c < y / c", "x / c < y / c");
    }

    #[test]
    fn expression_with_proven_sign_compared_with_zero() {
        simplifies("|x| >= 0", "true");
        simplifies("|x| < 0", "false");
        simplifies("0 <= pow(x, 2)", "true");
        simplifies("0 > |x| + |y|", "false");
        simplifies("|x| <= 0", "x == 0");
        simplifies("0 >= |x|", "x == 0");
        simplifies("|x| == 0", "x == 0");
        simplifies("x >= 0", "x >= 0");
        simplifies("|x| > 0", "|x| > 0");
    }

    #[test]
    fn comparison_of_constants() {
        simplifies("1 < 2", "true");
        simplifies("2 <= 1", "false");
        simplifies("1 + 1 == 2", "true");
        simplifies("-1 > 0", "false");
    }

    #[test]
    fn sides_in_another_order_are_equal() {
        simplifies("a + b == b + a", "true");
        simplifies("(a == b) == (b == a)", "true");
    }

    #[test]
    fn comparison_of_a_term_with_itself() {
        simplifies("x == x", "true");
        simplifies("x <= x", "true");
        simplifies("x >= x", "true");
        simplifies("x < x", "false");
        simplifies("x > x", "false");
        simplifies("x + 1 < 1 + x", "false");
    }

    #[test]
    fn common_terms_cancel() {
        simplifies("x + 2 < y + 2", "x < y");
        simplifies("2 + x == 2 + y", "x == y");
        simplifies("x - 3 >= y - 3", "x >= y");
        simplifies("5 - x < 5 - y", "y < x");
        simplifies("2x < 2y", "x < y");
    }

    #[test]
    fn negations_reverse_the_order() {
        simplifies("-x < -y", "y < x");
        simplifies("-2x < -2y", "y < x");
    }

    #[test]
    fn difference_compared_with_zero() {
        simplifies("x - y < 0", "x < y");
        simplifies("0 <= x - y", "y <= x");
    }

    #[test]
    fn logical_negation_of_comparison() {
        simplifies("-(x < y)", "x >= y");
        simplifies("-(x <= y)", "x > y");
        simplifies("-(x > y)", "x <= y");
        simplifies("-(x >= y)", "x < y");
        simplifies("--(x < y)", "x < y");
    }
}

mod piecewise {
    use super::*;

    #[test]
    fn arm_with_constant_condition_in_any_position() {
        simplifies(
            "{a if false; b if c > 0; d if e > 0; otherwise f}",
            "{b if c > 0; d if e > 0; otherwise f}",
        );
        simplifies(
            "{a if c > 0; b if d > 0; e if true; otherwise f}",
            "{a if c > 0; b if d > 0; otherwise e}",
        );
        simplifies("{a if 1 < 2; otherwise b}", "a");
    }

    #[test]
    fn nested_and_repeated_arms() {
        simplifies(
            "{a if c > 0; otherwise {b if d > 0; otherwise e}}",
            "{a if c > 0; b if d > 0; otherwise e}",
        );
        simplifies(
            "{a if c > 0; b if c > 0; otherwise d}",
            "{a if c > 0; otherwise d}",
        );
        simplifies(
            "{a if c > 0; b if 0 < c; otherwise d}",
            "{a if c > 0; otherwise d}",
        );
        simplifies(
            "{a if c > 0; b if d > 0; b if e > 0; otherwise b}",
            "{a if c > 0; otherwise b}",
        );
    }

    #[test]
    fn arm_with_constant_condition() {
        simplifies("{1 if true; otherwise 2}", "1");
        simplifies("{1 if false; otherwise 2}", "2");
        simplifies(
            "{1 if false; 2 if x > 0; otherwise 3}",
            "{2 if x > 0; otherwise 3}",
        );
        simplifies(
            "{1 if x > 0; 2 if false; otherwise 3}",
            "{1 if x > 0; otherwise 3}",
        );
        simplifies(
            "{1 if x > 0; 2 if true; otherwise 3}",
            "{1 if x > 0; otherwise 2}",
        );
    }

    #[test]
    fn condition_that_simplifies_to_a_constant() {
        simplifies("{1 if x < x; otherwise 2}", "2");
        simplifies("{1 if x == x; otherwise 2}", "1");
        simplifies(
            "{1 if x < x; 2 if x > 0; otherwise 3}",
            "{2 if x > 0; otherwise 3}",
        );
        simplifies(
            "{1 if x > 0; 2 if x <= x; otherwise 3}",
            "{1 if x > 0; otherwise 2}",
        );
    }

    #[test]
    fn arms_with_the_same_value() {
        simplifies("{x if x > 0; otherwise x}", "x");
        simplifies(
            "{1 if x > 0; 2 if x < 0; otherwise 2}",
            "{1 if x > 0; otherwise 2}",
        );
        simplifies("{1 if x > 0; 1 if x < 0; otherwise 1}", "1");
    }

    #[test]
    fn alternative_forms_are_not_in_the_default_set() {
        simplifies("{-x if x < 0; otherwise x}", "{-x if x < 0; otherwise x}");
    }
}

mod plus_or_minus {
    use super::*;

    #[test]
    fn equal_operands_with_plus_or_minus_do_not_cancel() {
        simplifies("(x ± 1) - (x ± 1)", "(x ± 1) - (x ± 1)");
        simplifies("(x ± 1) / (x ± 1)", "(x ± 1) / (x ± 1)");
        simplifies("(0 ± 2x) * (0 ± 2x)", "(0 ± 2x) * (0 ± 2x)");
    }

    #[test]
    fn plus_or_minus_zero() {
        simplifies("x ± 0", "x");
    }
}

mod undefined {
    use super::*;
    use crate::simplify;

    /// Checks that [simplify] does not change an expression that has no
    /// value at each point. The check by evaluation cannot compare such an
    /// expression.
    #[track_caller]
    fn unchanged(s: &str) {
        let mut n = Node::try_from(s).unwrap();
        assert_eq!(simplify(&mut n), Ok(()));
        assert_eq!(n, Node::try_from(s).unwrap(), "`{s}` became `{n}`");
    }

    #[test]
    fn zero_divided_by_zero_does_not_change() {
        unchanged("0 / 0");
    }

    #[test]
    fn power_of_power_with_exponent_that_is_not_an_integer_does_not_change() {
        unchanged("pow(pow(x, 2), 0.5)");
        unchanged("pow(pow(x, 2), 1 / 2)");
    }

    #[test]
    fn comparison_with_operand_that_has_no_value_does_not_change() {
        unchanged("1 / 0 < 2");
        unchanged("1 / 0 >= 0");
        unchanged("1 / 0 < 0");
    }

    #[test]
    fn rule_keeps_constant_subexpression_with_no_value() {
        let mut n = Node::try_from("|(1 / 0) * 3|").unwrap();
        assert_eq!(simplify(&mut n), Ok(()));
        assert_eq!(n, Node::try_from("3 * (1 / 0)").unwrap());
    }
}

/// Tests for the collection of like terms and like factors in sums and
/// products of any shape.
mod collection {
    use super::*;

    /// The constant terms of a sum combine into one constant term.
    #[test]
    fn constant_offsets_in_any_position_combine() {
        simplifies("(x + 2) + 3", "x + 5");
        simplifies("(x * y + 0.5) + 1", "x * y + 1.5");
        simplifies("(x + 5) - 2", "x + 3");
        simplifies("(x + 2) - 5", "x - 3");
        simplifies("(x + 2) - 2", "x");
        simplifies("(x - 2) + 5", "x + 3");
        simplifies("(x - 5) + 2", "x - 3");
        simplifies("(x - 2) - 3", "x - 5");
        simplifies("(2x - 0.5) - 1", "2x - 1.5");
        simplifies("(5 - x) + 2", "7 - x");
        simplifies("(5 - x) - 2", "3 - x");
        simplifies("(2 - x) - 5", "-(x + 3)");
        simplifies("5 - (x + 2)", "3 - x");
        simplifies("2 - (x + 5)", "-(x + 3)");
        simplifies("5 - (x - 2)", "7 - x");
    }

    /// A term and its negation cancel in any position of a sum.
    #[test]
    fn terms_cancel_in_any_position() {
        simplifies("(a + b) - a", "b");
        simplifies("(2x + y * z) - 2x", "y * z");
        simplifies("(a + b) - b", "a");
        simplifies("(a - b) + b", "a");
        simplifies("b + (a - b)", "a");
        simplifies("(x - 2y) + 2y", "x");
        simplifies("a - (a + b)", "-b");
        simplifies("x - (x + 1)", "-1");
        simplifies("a - (b + a)", "-b");
        simplifies("x - (2y + x)", "-(2y)");
        simplifies("a - (a - b)", "b");
        simplifies("2x - (2x - 1)", "1");
        simplifies("(a - b) - a", "-b");
        simplifies("(x - 1) - x", "-1");
        simplifies("a + (b + (c - a))", "b + c");
        simplifies("(x + 1) + (y - (1 + x))", "y");
    }

    /// Factors with the same base combine into one power.
    #[test]
    fn equal_bases_combine() {
        simplifies("x * x", "pow(x, 2)");
        simplifies("(x + 1) * (x + 1)", "pow(x + 1, 2)");
        simplifies("x * (y * x)", "pow(x, 2) * y");
        simplifies("x * pow(x, -1)", "1");
        simplifies("x * pow(x, -3)", "1 / pow(x, 2)");
        simplifies("pow(x, 2) / pow(x, 5)", "1 / pow(x, 3)");
        simplifies("x * pow(x, n)", "pow(x, n + 1)");
        simplifies("pow(x, m) / pow(x, n)", "pow(x, m - n)");
    }

    /// The constant factors of a product combine into one coefficient.
    #[test]
    fn constant_coefficients_combine() {
        simplifies("2 * 3x", "6x");
        simplifies("3x * 2", "6x");
        simplifies("0.5 * (4 * (x + y))", "2 * (x + y)");
        simplifies("2x * 3x", "6 * pow(x, 2)");
        simplifies("0.5 * (x + 1) * (4 * (x + 1))", "2 * pow(x + 1, 2)");
        simplifies("(x*4) * 3x", "12 * pow(x, 2)");
        simplifies("(3x) / (2x)", "1.5");
    }
}

/// Tests for the sine and the cosine.
mod trig {
    use super::*;

    /// The rules use the symmetry of the sine and the cosine.
    #[test]
    fn sine_and_cosine_use_their_symmetry() {
        simplifies("sin(-x)", "-sin(x)");
        simplifies("cos(-x)", "cos(x)");
        simplifies("cos(|x + 1|)", "cos(x + 1)");
        simplifies("cos(-|x|)", "cos(x)");
        simplifies("sin(-x) + sin(x)", "0");
        simplifies("-sin(-(x + y))", "sin(x + y)");
    }

    /// The sine and the cosine of zero have exact values.
    #[test]
    fn sine_and_cosine_of_zero() {
        simplifies("sin(0)", "0");
        simplifies("cos(0)", "1");
        simplifies("sin(x - x) + 2 * cos(y - y)", "2");
        simplifies("x * cos(0 * y)", "x");
    }

    /// A sine or a cosine is a term or a factor as each other expression.
    #[test]
    fn sine_and_cosine_combine_as_like_terms() {
        simplifies("sin(x) + sin(x)", "2 * sin(x)");
        simplifies("cos(x) * cos(x)", "pow(cos(x), 2)");
        simplifies("sin(x + 0) / sin(x)", "1");
        simplifies("sin(x) + cos(x)", "sin(x) + cos(x)");
    }
}

/// Tests for the remainder of the floored division.
mod remainder {
    use super::*;

    #[test]
    fn remainder_with_a_known_value() {
        simplifies("rem(0, x)", "0");
        simplifies("rem(x, x)", "0");
        simplifies("rem(x + y, y + x)", "0");
        simplifies("rem(x - x, 3) + 1", "1");
    }

    #[test]
    fn second_remainder_with_the_same_divisor_is_removed() {
        simplifies("rem(rem(x, 24), 24)", "rem(x, 24)");
        simplifies("rem(rem(rem(x, y), y), y)", "rem(x, y)");
        simplifies("rem(rem(x, 24), 12)", "rem(rem(x, 24), 12)");
    }

    /// A remainder is a term or a factor as each other expression.
    #[test]
    fn remainder_combines_as_a_like_term() {
        simplifies("rem(x, 3) + rem(x, 3)", "2 * rem(x, 3)");
        simplifies("rem(x + 0, 3) - rem(x, 3)", "0");
        simplifies("|rem(x, 3)|", "rem(x, 3)");
        simplifies("|rem(x, y)|", "|rem(x, y)|");
    }
}

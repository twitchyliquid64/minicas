//! Tests of [simplify] on whole expressions.
//!
//! Each test checks the result of [simplify]. Each test also checks by
//! evaluation that the result has the values of the original expression.

use crate::numeric::check_equivalent;
use crate::simplify;
use minicas_core::ast::Node;

/// The set of rules that [simplify] applies.
#[derive(Debug, Clone, Copy)]
enum RuleSet {
    /// The simplification rules.
    Simplify,
    /// All rules, which include the factorisation rules.
    All,
}

/// Checks that [simplify] with the rule set changes `from` to `to`.
#[track_caller]
fn check(rules: RuleSet, from: &str, to: &str) {
    let original = Node::try_from(from).unwrap();
    let mut n = original.clone();
    simplify(&mut n, matches!(rules, RuleSet::All)).unwrap();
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
    check(RuleSet::Simplify, from, to);
}

/// Checks that all rules change `from` to `to`.
#[track_caller]
fn simplifies_all(from: &str, to: &str) {
    check(RuleSet::All, from, to);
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

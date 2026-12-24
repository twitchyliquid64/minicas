//! Tests of [simplify] on random expressions.
//!
//! The rule tests and the end-to-end tests check expressions that a person
//! chose. Rules can also interact in ways that nobody tested. These tests
//! make many random expressions from a fixed seed and check that
//! [simplify] succeeds and keeps the values of each expression.
//!
//! A root that is not exact has an `f64` value. Other operations can make
//! its rounding error large: the cube root of a rounding error near zero is
//! not near zero. So the values of an expression with roots are not
//! compared. For such an expression, the tests only check that [simplify]
//! succeeds.

use crate::numeric::{CheckError, check_equivalent};
use crate::{RuleSet, SimplifyError, SimplifyOptions, expand, simplify_with};
use minicas_core::ast::Coefficients;
use minicas_core::ast::Node;

/// The number of random expressions that each test checks.
const COUNT: usize = 1000;

/// The maximum depth of a random expression.
const MAX_DEPTH: u32 = 4;

/// A pseudo-random number generator with a fixed seed, so that each run
/// checks the same expressions. It is a linear congruential generator.
struct Rng(u64);

impl Rng {
    /// Returns the next number in the range `0..n`.
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        // The high bits of the state are more random than the low bits.
        ((self.0 >> 33) % n as u64) as usize
    }

    /// Returns a random item of the slice.
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

/// Selects whether a random expression can contain roots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Roots {
    Allowed,
    Excluded,
}

/// Returns the text of a random numeric expression. The leaves use few
/// variables and constants, so that like terms and equal operands are
/// common.
fn expression(rng: &mut Rng, depth: u32, roots: Roots) -> String {
    if depth == 0 || rng.below(4) == 0 {
        return rng
            .pick(&["x", "y", "x", "y", "z", "0", "1", "2", "3", "2x"])
            .to_string();
    }
    let mut operand = || expression(rng, depth - 1, roots);
    let (a, b) = (operand(), operand());
    let choice = match (rng.below(12), roots) {
        // Replace a root with a sum.
        (7 | 8, Roots::Excluded) => 0,
        (choice, _) => choice,
    };
    match choice {
        0 => format!("({a} + {b})"),
        1 => format!("({a} - {b})"),
        2 => format!("({a} * {b})"),
        3 => format!("({a} / {b})"),
        4 => format!("-({a})"),
        5 => format!("|{a}|"),
        6 => {
            let exponent = rng.pick(&["-2", "-1", "0", "1", "2", "3"]);
            format!("pow({a}, {exponent})")
        }
        7 => format!("sqrt({a})"),
        8 => format!("root({a}, 3)"),
        9 => format!("{}({a}, {b})", rng.pick(&["min", "max"])),
        10 => format!("({a} ± {b})"),
        _ => {
            let condition = comparison(rng, depth - 1);
            format!("{{{a} if {condition}; otherwise {b}}}")
        }
    }
}

/// Returns the text of a random numeric expression that can contain roots.
fn expression_with_roots(rng: &mut Rng, depth: u32) -> String {
    expression(rng, depth, Roots::Allowed)
}

/// Returns the text of a random numeric expression with no roots.
fn expression_without_roots(rng: &mut Rng, depth: u32) -> String {
    expression(rng, depth, Roots::Excluded)
}

/// Selects what a test checks for each random expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Check {
    /// [simplify] succeeds, and the result has the values of the original
    /// expression.
    Values,
    /// [simplify] succeeds.
    Success,
}

/// Returns the text of a random comparison of two numeric expressions,
/// sometimes with a logical negation.
fn comparison(rng: &mut Rng, depth: u32) -> String {
    let (a, b) = (
        expression(rng, depth, Roots::Excluded),
        expression(rng, depth, Roots::Excluded),
    );
    let op = rng.pick(&["==", "<", "<=", ">", ">="]);
    if rng.below(4) == 0 {
        format!("-({a} {op} {b})")
    } else {
        format!("{a} {op} {b}")
    }
}

/// Simplifies each random expression with the options and returns a
/// description of each failure.
fn failures(
    options: impl Into<SimplifyOptions>,
    make: fn(&mut Rng, u32) -> String,
    check: Check,
) -> Vec<String> {
    let options = options.into();
    failures_of(|n| simplify_with(n, options.clone()), make, check)
}

/// Returns the options that apply the rule set and keep each constant
/// coefficient as one constant.
fn whole(rules: RuleSet) -> SimplifyOptions {
    SimplifyOptions::new(rules).coefficients(Coefficients::Whole)
}

/// Applies the operation to each random expression and returns a
/// description of each failure.
fn failures_of(
    operation: impl Fn(&mut Node) -> Result<(), SimplifyError>,
    make: fn(&mut Rng, u32) -> String,
    check: Check,
) -> Vec<String> {
    let mut rng = Rng(0x5eed);
    (0..COUNT)
        .map(|_| make(&mut rng, MAX_DEPTH))
        .filter_map(|text| {
            let original = Node::try_from(text.as_str())
                .unwrap_or_else(|e| panic!("`{text}` does not parse: {e}"));
            let mut n = original.clone();
            if let Err(e) = operation(&mut n) {
                return Some(format!("`{text}`: {e}"));
            }
            if check == Check::Success {
                return None;
            }
            match check_equivalent(&original, &n) {
                Ok(()) | Err(CheckError::NeverDefined(_)) => None,
                Err(e @ CheckError::Differ(_)) => Some(format!("`{text}`: {e}")),
            }
        })
        .collect()
}

#[test]
fn simplify_keeps_values_of_random_expressions() {
    let failures = failures(RuleSet::Default, expression_without_roots, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_all_rules_keeps_values_of_random_expressions() {
    let failures = failures(RuleSet::All, expression_without_roots, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_keeps_values_of_random_comparisons() {
    let failures = failures(RuleSet::Default, comparison, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_succeeds_for_random_expressions_with_roots() {
    let failures = failures(RuleSet::Default, expression_with_roots, Check::Success);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_all_rules_succeeds_for_random_expressions_with_roots() {
    let failures = failures(RuleSet::All, expression_with_roots, Check::Success);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_all_rules_keeps_values_of_random_comparisons() {
    let failures = failures(RuleSet::All, comparison, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn expand_keeps_values_of_random_expressions() {
    let failures = failures_of(expand, expression_without_roots, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn expand_keeps_values_of_random_comparisons() {
    let failures = failures_of(expand, comparison, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn expand_succeeds_for_random_expressions_with_roots() {
    let failures = failures_of(expand, expression_with_roots, Check::Success);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Returns the text of a random product of sums minus a part of its
/// expansion, so that terms cancel.
fn cancelling_sum(rng: &mut Rng, depth: u32) -> String {
    let (a, b, c) = (
        expression_without_roots(rng, depth - 2),
        expression_without_roots(rng, depth - 2),
        expression_without_roots(rng, depth - 2),
    );
    match rng.below(4) {
        0 => format!("({a} + {b}) * {c} - {a} * {c}"),
        1 => format!("{c} * ({a} - {b}) + {b} * {c}"),
        2 => format!("pow({a} + {b}, 2) - pow({a}, 2) - pow({b}, 2)"),
        _ => format!("({a} + {b}) * ({a} - {b}) - pow({a}, 2) + {c}"),
    }
}

#[test]
fn simplify_keeps_values_of_random_sums_with_terms_that_cancel() {
    let failures = failures(RuleSet::Default, cancelling_sum, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_all_rules_keeps_values_of_random_sums_with_terms_that_cancel() {
    let failures = failures(RuleSet::All, cancelling_sum, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_whole_coefficients_keeps_values_of_random_expressions() {
    let failures = failures(
        whole(RuleSet::Default),
        expression_without_roots,
        Check::Values,
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_all_rules_and_whole_coefficients_keeps_values_of_random_expressions() {
    let failures = failures(whole(RuleSet::All), expression_without_roots, Check::Values);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_whole_coefficients_succeeds_for_random_expressions_with_roots() {
    let failures = failures(whole(RuleSet::All), expression_with_roots, Check::Success);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn simplify_with_whole_coefficients_does_not_change_its_result() {
    let mut rng = Rng(0x5eed);
    let failures: Vec<String> = [RuleSet::Default, RuleSet::All]
        .into_iter()
        .flat_map(|rules| {
            (0..COUNT)
                .map(|_| expression_without_roots(&mut rng, MAX_DEPTH))
                .collect::<Vec<_>>()
                .into_iter()
                .map(move |text| (rules, text))
        })
        .filter_map(|(rules, text)| {
            let mut once = Node::try_from(text.as_str()).unwrap();
            simplify_with(&mut once, whole(rules)).unwrap();
            let mut twice = once.clone();
            simplify_with(&mut twice, whole(rules)).unwrap();
            (once != twice).then(|| format!("`{text}`: `{once}` became `{twice}`"))
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Applies each rule of the set once to each node of `n`, in order of name.
/// The function tests each rule on each node and does not use the index of
/// the rules.
fn apply_each_rule(n: &mut Node, set: RuleSet) {
    n.walk_mut(minicas_core::ast::Order::Post, &mut |n| {
        crate::RULES
            .values()
            .filter(|rule| set.contains(rule))
            .for_each(|rule| {
                rule.eval(n).expect("the action of the rule succeeds");
            });
    });
}

#[test]
fn rule_index_gives_the_result_of_a_test_of_each_rule() {
    for set in [RuleSet::Default, RuleSet::All] {
        let options = SimplifyOptions::new(set);
        for make in [expression_with_roots, comparison] {
            let mut rng = Rng(0x5eed);
            for text in (0..COUNT).map(|_| make(&mut rng, MAX_DEPTH)) {
                let mut expected = Node::try_from(text.as_str()).unwrap();
                let mut n = expected.clone();
                apply_each_rule(&mut expected, set);
                crate::apply_rules(&mut n, &options).unwrap();
                assert_eq!(n, expected, "`{text}` with {set:?}");
            }
        }
    }
}

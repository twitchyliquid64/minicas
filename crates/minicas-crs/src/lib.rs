//! Mechanical simplification / factorization rules for algebraic expressions.
//!
//! Companion crate to [minicas_core].
//!
//! ```
//! # use minicas_crs::{RuleSet, simplify, simplify_with};
//! # use minicas_core::ast::Node;
//! let mut n: Node = "5x * 2x".parse().unwrap();
//! simplify(&mut n).unwrap();
//! assert_eq!(n, "10 * pow(x, 2)".parse().unwrap());
//!
//! // RuleSet::All also applies the factorisation rules.
//! let mut n: Node = "x * y + x".parse().unwrap();
//! simplify_with(&mut n, RuleSet::All).unwrap();
//! assert_eq!(n, "(y + 1) * x".parse().unwrap());
//! ```

use minicas_core::ast::{Node, Order};
use minicas_core::rules::{ActionError, Rule, RuleSpec};
use std::collections::BTreeMap;
use std::sync::LazyLock;
use toml::de;

include!(concat!(env!("OUT_DIR"), "/rules.rs"));

#[cfg(test)]
mod e2e;
#[cfg(test)]
mod numeric;
#[cfg(test)]
mod random;

/// Returns all CRS rules.
fn rules() -> BTreeMap<String, RuleSpec> {
    de::from_str::<BTreeMap<String, RuleSpec>>(RULES_SRC)
        .expect("build.rs checks that each rule file parses")
}

/// The rules, in order of name. A fixed order makes the result of
/// [simplify] the same in each process.
static RULES: LazyLock<BTreeMap<String, Rule>> = LazyLock::new(|| {
    rules()
        .into_iter()
        .map(|(name, spec)| {
            let rule = spec
                .try_into()
                .expect("build.rs checks that each rule spec converts to a rule");
            (name, rule)
        })
        .collect()
});

/// The maximum number of passes of the rules over the expression.
pub const MAX_PASSES: usize = 50;

/// An error from [simplify].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SimplifyError {
    /// A rule matched, but its action failed.
    #[error("rule `{rule}` failed")]
    Rule {
        rule: String,
        #[source]
        source: ActionError,
    },
    /// The expression still changed after [MAX_PASSES] passes. The rules can
    /// rewrite the expression in a cycle.
    #[error("the expression still changed after {MAX_PASSES} passes")]
    NoFixedPoint,
}

/// The set of rules that [simplify_with] applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuleSet {
    /// The simplification rules. [simplify] applies this set.
    Default,
    /// The simplification rules and the factorisation rules: each rule that
    /// is not an alternative form. Each pass also factors the sums with
    /// [factor_common_factors](minicas_core::ast::factor_common_factors),
    /// which finds a common factor in any position of each term.
    ///
    /// No rule set contains an alternative form (`alt_form = true`), such as
    /// the rules that write a piecewise function as `min`, `max` or `abs`.
    /// An alternative form is not simpler, and some alternative forms undo
    /// each other.
    All,
}

impl RuleSet {
    /// Returns true if the set contains the rule.
    fn contains(self, rule: &Rule) -> bool {
        match self {
            Self::Default => rule.meta.is_simplify,
            Self::All => rule.meta.is_simplify || !rule.meta.alt_form,
        }
    }
}

/// Simplifies the expression with the default rules. It applies the rules
/// and combines like terms until the expression does not change.
///
/// Each pass applies the rules, then combines the like terms of each sum and
/// the like factors of each product with
/// [collect_like_terms](minicas_core::ast::collect_like_terms). The pass then
/// removes the arms of each piecewise function that do not change its value
/// with [prune_piecewise](minicas_core::ast::prune_piecewise).
///
/// # Errors
///
/// Returns [SimplifyError::Rule] if the action of a rule fails, and
/// [SimplifyError::NoFixedPoint] if the expression still changes after
/// [MAX_PASSES] passes. The node can be partly simplified when an error occurs.
///
/// ```
/// # use minicas_crs::simplify;
/// # use minicas_core::ast::Node;
/// let mut n: Node = "(a - a) / b".parse().unwrap();
/// simplify(&mut n).unwrap();
/// assert_eq!(n, Node::constant(0));
///
/// let mut n: Node = "x + y - x + 2y".parse().unwrap();
/// simplify(&mut n).unwrap();
/// assert_eq!(n, 3 * Node::var("y"));
/// ```
pub fn simplify(n: &mut Node) -> Result<(), SimplifyError> {
    simplify_with(n, RuleSet::Default)
}

/// Simplifies the expression with the rule set. See [simplify].
///
/// # Errors
///
/// Returns the same errors as [simplify].
///
/// ```
/// # use minicas_crs::{RuleSet, simplify_with};
/// # use minicas_core::ast::Node;
/// let mut n: Node = "a * x + b * x".parse().unwrap();
/// simplify_with(&mut n, RuleSet::All).unwrap();
/// assert_eq!(n, "(a + b) * x".parse().unwrap());
/// ```
pub fn simplify_with(n: &mut Node, rules: RuleSet) -> Result<(), SimplifyError> {
    for _ in 0..MAX_PASSES {
        if !simplify_pass(n, rules)? {
            return Ok(());
        }
    }
    Err(SimplifyError::NoFixedPoint)
}

/// Applies each enabled rule once to each node of `n`, then combines like
/// terms and removes the arms of piecewise functions that do not change the
/// value. [RuleSet::All] also factors the sums. Returns true if the
/// expression changed.
fn simplify_pass(n: &mut Node, rules: RuleSet) -> Result<bool, SimplifyError> {
    let mut rule_matched = false;
    let mut error = None;

    // walk_mut cannot stop early. After an error, skip the remaining nodes.
    n.walk_mut(Order::Post, &mut |n| {
        for (name, rule) in RULES.iter() {
            if error.is_some() {
                break;
            }
            if rules.contains(rule) {
                match rule.eval(n) {
                    Ok(matched) => rule_matched |= matched,
                    Err(source) => {
                        error = Some(SimplifyError::Rule {
                            rule: name.clone(),
                            source,
                        })
                    }
                }
            }
        }
    });

    error.map_or(Ok(()), Err)?;
    let collected = minicas_core::ast::collect_like_terms(n);
    let pruned = minicas_core::ast::prune_piecewise(n);
    let factored = match rules {
        RuleSet::Default => false,
        RuleSet::All => minicas_core::ast::factor_common_factors(n),
    };
    Ok(rule_matched || collected || pruned || factored)
}

#[cfg(test)]
fn do_test_rule(name: &str) {
    let rule = RULES.get(name).expect("rule doesnt exist");
    if let Err(e) = rule.self_test() {
        panic!("{e}");
    }
}

#[cfg(test)]
#[test]
fn test_simplify_rules() {
    // Shouldnt try and do constant folding
    let mut n = Node::try_from("1 + 1").unwrap();
    simplify(&mut n).unwrap();
    assert_eq!(n, Node::try_from("1 + 1").unwrap());

    // Two steps: a-a to 0, then 0/b to 0.
    let mut n = Node::try_from("(a - a) / b").unwrap();
    simplify(&mut n).unwrap();
    assert_eq!(n, Node::try_from("0").unwrap());

    // Combining coefficients
    let mut n = Node::try_from("3 * 5x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("15x").unwrap());

    let mut n = Node::try_from("5x -- 2x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("7x").unwrap());
    let mut n = Node::try_from("5x * 2x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());
}

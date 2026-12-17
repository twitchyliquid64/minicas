//! Mechanical simplification / factorization rules for algebraic expressions.
//!
//! Companion crate to [minicas_core].
//!
//! ```
//! # use minicas_crs::simplify;
//! # use minicas_core::ast::*;
//! let mut n = Node::try_from("5x * 2x").unwrap();
//!
//! // true means apply the full set of rules (i.e. factorization rules)
//! simplify(&mut n, true).unwrap();
//!
//! assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());
//! ```

use minicas_core::ast::{AstNode, Node};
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

/// Applies the simplification rules to the expression, and combines like
/// terms, until the expression does not change.
///
/// Each pass applies the rules, then combines the like terms of each sum and
/// the like factors of each product with
/// [collect_like_terms](minicas_core::ast::collect_like_terms). When `all`
/// is true, the factorisation rules and other rules that are not in the
/// default set also apply.
///
/// # Errors
///
/// Returns [SimplifyError::Rule] if the action of a rule fails, and
/// [SimplifyError::NoFixedPoint] if the expression still changes after
/// [MAX_PASSES] passes. The node can be partly simplified when an error occurs.
///
/// ```
/// # use minicas_crs::simplify;
/// # use minicas_core::ast::{AstNode, Node};
/// let mut n = Node::try_from("(a - a) / b").unwrap();
/// simplify(&mut n, false).unwrap();
/// assert_eq!(n, Node::try_from("0").unwrap());
///
/// let mut n = Node::try_from("x + y - x + 2y").unwrap();
/// simplify(&mut n, false).unwrap();
/// assert_eq!(n, Node::try_from("3y").unwrap());
/// ```
pub fn simplify(n: &mut Node, all: bool) -> Result<(), SimplifyError> {
    for _ in 0..MAX_PASSES {
        if !simplify_pass(n, all)? {
            return Ok(());
        }
    }
    Err(SimplifyError::NoFixedPoint)
}

/// Applies each enabled rule once to each node of `n`, then combines like
/// terms. Returns true if the expression changed.
fn simplify_pass(n: &mut Node, all: bool) -> Result<bool, SimplifyError> {
    let mut rule_matched = false;
    let mut error = None;

    // walk_mut cannot stop a depth-first walk early. After an error, skip the
    // remaining nodes.
    n.walk_mut(true, &mut |n| {
        for (name, rule) in RULES.iter() {
            if error.is_some() {
                break;
            }
            if (all && !rule.meta.alt_form) || rule.meta.is_simplify {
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
        error.is_none()
    });

    error.map_or(Ok(()), Err)?;
    let collected = minicas_core::ast::collect_like_terms(n);
    Ok(rule_matched || collected)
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
    simplify(&mut n, false).unwrap();
    assert_eq!(n, Node::try_from("1 + 1").unwrap());

    // Two steps: a-a to 0, then 0/b to 0.
    let mut n = Node::try_from("(a - a) / b").unwrap();
    simplify(&mut n, false).unwrap();
    assert_eq!(n, Node::try_from("0").unwrap());

    // Combining coefficients
    let mut n = Node::try_from("3 * 5x").unwrap();
    simplify(&mut n, true).unwrap();
    assert_eq!(n, Node::try_from("15x").unwrap());

    let mut n = Node::try_from("5x -- 2x").unwrap();
    simplify(&mut n, true).unwrap();
    assert_eq!(n, Node::try_from("7x").unwrap());
    let mut n = Node::try_from("5x * 2x").unwrap();
    simplify(&mut n, true).unwrap();
    assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());
}

//! Removal of the arms of a piecewise function that do not change its
//! value.

use crate::TyValue;
use crate::ast::{Node, Order, Piecewise, same_up_to_order};

/// Returns true if the node is the boolean constant with the value.
fn is_bool_constant(n: &Node, value: bool) -> bool {
    n.as_const()
        .is_some_and(|c| c.value() == &TyValue::Bool(value))
}

/// Returns true if the two expressions are equal and have one value each.
/// Two equal expressions with a `±` do not have the same value.
fn same_value(a: &Node, b: &Node) -> bool {
    !a.has_plus_or_minus() && same_up_to_order(a, b)
}

/// Returns the piecewise function without the arms that do not change its
/// value, or `None` if each arm is necessary.
fn prune(p: &Piecewise) -> Option<Node> {
    // A piecewise function in the otherwise value continues the list of
    // arms.
    let (inner_arms, otherwise): (&[(Node, Node)], &Node) = match p.else_branch() {
        Node::Piecewise(inner) => (&inner.r#if, inner.else_branch()),
        otherwise => (&[], otherwise),
    };

    // An arm with the condition `false` never applies.
    let live: Vec<&(Node, Node)> = p
        .iter_branches()
        .chain(inner_arms)
        .filter(|(_, condition)| !is_bool_constant(condition, false))
        .collect();

    // An arm with the condition `true` always applies if the evaluation
    // reaches it. Its body is the otherwise value, and the later arms never
    // apply.
    let (live, otherwise) = match live
        .iter()
        .position(|(_, condition)| is_bool_constant(condition, true))
    {
        Some(first_true) => (&live[..first_true], &live[first_true].0),
        None => (&live[..], otherwise),
    };

    // An arm never applies if an earlier arm has the same condition.
    let distinct = live
        .iter()
        .fold(Vec::<&(Node, Node)>::new(), |mut kept, arm| {
            if !kept.iter().any(|earlier| same_value(&earlier.1, &arm.1)) {
                kept.push(arm);
            }
            kept
        });

    // A last arm with the otherwise value as its body does not change the
    // value.
    let redundant = distinct
        .iter()
        .rev()
        .take_while(|(body, _)| same_value(body, otherwise))
        .count();
    let arms = &distinct[..distinct.len() - redundant];

    let pruned = if arms.is_empty() {
        otherwise.clone()
    } else {
        Piecewise::new(
            arms.iter().map(|arm| (*arm).clone()).collect(),
            otherwise.clone(),
        )
        .into()
    };
    let unchanged = matches!(&pruned, Node::Piecewise(pruned) if pruned == p);
    (!unchanged).then_some(pruned)
}

/// Removes the arms of each piecewise function in the expression that do
/// not change its value. Returns true if the expression changed.
///
/// The function removes these arms:
///
/// - An arm with the condition `false`.
/// - Each arm after an arm with the condition `true`. The body of that arm
///   becomes the otherwise value.
/// - An arm with the same condition as an earlier arm.
/// - A last arm with the otherwise value as its body.
///
/// A piecewise function in the otherwise value of another piecewise
/// function becomes arms of the outer piecewise function. A piecewise
/// function with no arms becomes its otherwise value.
///
/// The result can have a value where the original expression has no value,
/// because a removed condition is not evaluated.
///
/// ```
/// # use minicas_core::ast::{Node, prune_piecewise};
/// let mut n: Node = "{a if false; b if x > 0; c if 0 < x; otherwise d}".parse().unwrap();
/// assert!(prune_piecewise(&mut n));
/// assert_eq!(n, "{b if x > 0; otherwise d}".parse().unwrap());
///
/// let mut n: Node = "{a if x > 0; otherwise {b if y > 0; otherwise c}}".parse().unwrap();
/// assert!(prune_piecewise(&mut n));
/// assert_eq!(n, "{a if x > 0; b if y > 0; otherwise c}".parse().unwrap());
///
/// let mut n: Node = "{a if x > 0; otherwise b}".parse().unwrap();
/// assert!(!prune_piecewise(&mut n));
/// ```
pub fn prune_piecewise(n: &mut Node) -> bool {
    let mut changed = false;
    n.walk_mut(Order::Post, &mut |n| {
        // Prune again after each change. The body of an arm with the
        // condition `true` becomes the otherwise value, and that body can
        // be a piecewise function.
        while let Some(pruned) = match n {
            Node::Piecewise(p) => prune(p),
            _ => None,
        } {
            *n = pruned;
            changed = true;
        }
    });
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checks that [prune_piecewise] changes `from` to `to`.
    #[track_caller]
    fn prunes(from: &str, to: &str) {
        let mut n = Node::try_from(from).unwrap();
        assert!(prune_piecewise(&mut n), "`{from}` did not change");
        assert_eq!(n, Node::try_from(to).unwrap(), "`{from}` became `{n}`");
    }

    /// Checks that [prune_piecewise] does not change `s`.
    #[track_caller]
    fn unchanged(s: &str) {
        let mut n = Node::try_from(s).unwrap();
        assert!(!prune_piecewise(&mut n), "`{s}` became `{n}`");
    }

    #[test]
    fn arm_with_false_condition_is_removed_in_any_position() {
        prunes(
            "{a if false; b if c > 0; d if e > 0; otherwise f}",
            "{b if c > 0; d if e > 0; otherwise f}",
        );
        prunes(
            "{a if c > 0; b if false; d if e > 0; otherwise f}",
            "{a if c > 0; d if e > 0; otherwise f}",
        );
        prunes("{a if false; b if false; otherwise c}", "c");
    }

    #[test]
    fn arm_with_true_condition_ends_the_arms() {
        prunes(
            "{a if c > 0; b if d > 0; e if true; g if h > 0; otherwise f}",
            "{a if c > 0; b if d > 0; otherwise e}",
        );
        prunes("{a if true; otherwise b}", "a");
    }

    #[test]
    fn arm_with_repeated_condition_is_removed() {
        prunes(
            "{a if c > 0; b if c > 0; otherwise d}",
            "{a if c > 0; otherwise d}",
        );
        prunes(
            "{a if c > 0; b if 0 < c; otherwise d}",
            "{a if c > 0; otherwise d}",
        );
        unchanged("{a if c > 0; b if c >= 0; otherwise d}");
    }

    #[test]
    fn last_arms_with_the_otherwise_value_are_removed() {
        prunes(
            "{a if c > 0; b if d > 0; b if e > 0; otherwise b}",
            "{a if c > 0; otherwise b}",
        );
        prunes("{a if c > 0; otherwise a}", "a");
        unchanged("{b if c > 0; a if d > 0; otherwise b}");
    }

    #[test]
    fn piecewise_in_the_otherwise_value_is_flattened() {
        prunes(
            "{a if c > 0; otherwise {b if d > 0; otherwise e}}",
            "{a if c > 0; b if d > 0; otherwise e}",
        );
        prunes(
            "{a if c > 0; otherwise {b if d > 0; otherwise {e if f > 0; otherwise g}}}",
            "{a if c > 0; b if d > 0; e if f > 0; otherwise g}",
        );
        unchanged("{{b if d > 0; otherwise e} if c > 0; otherwise a}");
    }

    #[test]
    fn bodies_with_plus_or_minus_are_not_equal() {
        unchanged("{a ± 1 if c > 0; otherwise a ± 1}");
    }

    #[test]
    fn piecewise_inside_an_expression_is_pruned() {
        prunes("1 + {a if false; otherwise b}", "1 + b");
    }

    #[test]
    fn piecewise_with_no_arms_is_its_otherwise_value() {
        prunes("{otherwise a}", "a");
    }

    #[test]
    fn arms_before_a_true_condition_stay() {
        unchanged("{a if c > 0; otherwise b}");
        prunes(
            "{a if c > 0; b if true; otherwise d}",
            "{a if c > 0; otherwise b}",
        );
        // The arm with the condition `true` gives the otherwise value, and
        // the arm before it then has that value as its body.
        prunes("{a if c > 0; a if true; otherwise d}", "a");
    }

    #[test]
    fn piecewise_body_of_a_true_arm_is_flattened() {
        prunes(
            "{a if c > 0; {b if d > 0; otherwise e} if true; otherwise f}",
            "{a if c > 0; b if d > 0; otherwise e}",
        );
        prunes(
            "{a if c > 0; {a if d > 0; otherwise a} if true; otherwise f}",
            "a",
        );
    }

    #[test]
    fn steps_combine() {
        prunes(
            "{a if false; b if c > 0; d if c > 0; otherwise {d if e > 0; f if true; otherwise g}}",
            "{b if c > 0; d if e > 0; otherwise f}",
        );
    }

    #[test]
    fn piecewise_in_a_body_or_a_condition_is_pruned() {
        prunes(
            "{{a if false; otherwise b} if c > 0; otherwise d}",
            "{b if c > 0; otherwise d}",
        );
        prunes(
            "{a if {b if true; otherwise c} > 0; otherwise d}",
            "{a if b > 0; otherwise d}",
        );
    }

    #[test]
    fn conditions_with_plus_or_minus_are_not_equal() {
        unchanged("{a if x ± 1 > 0; b if x ± 1 > 0; otherwise c}");
    }

    /// Returns the text of a random piecewise function. The bodies and the
    /// conditions come from short lists, so that equal ones are frequent.
    fn piecewise(rng: &mut crate::testing::Rng, depth: u32) -> String {
        const BODIES: &[&str] = &["a", "b", "x", "y", "0", "x + 1", "1 + x", "x ± 1", "1 / x"];
        const CONDITIONS: &[&str] = &[
            "true",
            "false",
            "x > 0",
            "0 < x",
            "x < y",
            "y > x",
            "x == y",
            "y == x",
            "x >= 0",
            "1 / x > 0",
            "x ± 1 > 0",
        ];
        let arms: String = (0..rng.below(5))
            .map(|_| {
                let body = if depth > 0 && rng.below(6) == 0 {
                    piecewise(rng, depth - 1)
                } else {
                    rng.pick(BODIES).to_string()
                };
                format!("{body} if {}; ", rng.pick(CONDITIONS))
            })
            .collect();
        let otherwise = if depth > 0 && rng.below(3) == 0 {
            piecewise(rng, depth - 1)
        } else {
            rng.pick(BODIES).to_string()
        };
        let whole = format!("{{{arms}otherwise {otherwise}}}");
        match rng.below(4) {
            0 => format!("1 + {whole}"),
            _ => whole,
        }
    }

    /// Returns the random piecewise functions for the tests.
    fn random_piecewise() -> Vec<Node> {
        let mut rng = crate::testing::Rng(0x9ece);
        (0..4000)
            .map(|_| Node::try_from(piecewise(&mut rng, 2).as_str()).unwrap())
            .collect()
    }

    #[test]
    fn random_piecewise_functions_keep_their_values() {
        let mut changed = 0;
        for original in random_piecewise() {
            let mut n = original.clone();
            let reported = prune_piecewise(&mut n);
            assert_eq!(reported, n != original, "`{original}` became `{n}`");
            assert_eq!(crate::testing::difference(&original, &n), None);
            changed += usize::from(reported);
        }
        assert!(changed > 2000, "only {changed} expressions changed");
    }

    #[test]
    fn pruned_random_piecewise_functions_do_not_change_again() {
        for original in random_piecewise() {
            let mut n = original.clone();
            prune_piecewise(&mut n);
            let pruned = n.clone();
            assert!(
                !prune_piecewise(&mut n),
                "`{original}`: `{pruned}` became `{n}`"
            );
        }
    }

    #[test]
    fn pruned_random_piecewise_functions_have_only_necessary_arms() {
        for original in random_piecewise() {
            let mut n = original.clone();
            prune_piecewise(&mut n);
            for p in n.iter().filter_map(|n| match n {
                Node::Piecewise(p) => Some(p),
                _ => None,
            }) {
                assert!(p.iter_branches().count() > 0, "`{n}` has no arms");
                assert!(
                    !matches!(p.else_branch(), Node::Piecewise(_)),
                    "`{n}` has a piecewise function as its otherwise value"
                );
                assert!(
                    p.iter_branches()
                        .all(|(_, c)| !is_bool_constant(c, true) && !is_bool_constant(c, false)),
                    "`{n}` has a constant condition"
                );
            }
        }
    }
}

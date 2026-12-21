//! Equality of expressions where the order of the operands of a commutative
//! operator is not important.

use crate::ast::{Binary, BinaryOp, CmpOp, Node, UnaryOp};

/// Returns true if a comparison with `a` has the value of a comparison with
/// `b` and the operands in the other order: `x < y` is `y > x`.
fn mirrored(a: BinaryOp, b: BinaryOp) -> bool {
    use CmpOp::*;
    match (a, b) {
        (BinaryOp::Cmp(LessThan(a)), BinaryOp::Cmp(GreaterThan(b)))
        | (BinaryOp::Cmp(GreaterThan(a)), BinaryOp::Cmp(LessThan(b))) => a == b,
        _ => false,
    }
}

/// Returns true if the operands of the operator can be in either order.
fn symmetric(op: BinaryOp) -> bool {
    op.commutative() || op == BinaryOp::Cmp(CmpOp::Equals)
}

/// Returns true if `a` and `b` are differences of the same two operands in
/// the other order: `x - y` and `y - x`.
fn reversed_differences(a: &Node, b: &Node) -> bool {
    match (a.as_binary(), b.as_binary()) {
        (Some(a), Some(b)) if a.op == BinaryOp::Sub && b.op == BinaryOp::Sub => {
            crossed_operands(a, b)
        }
        _ => false,
    }
}

/// Returns true if the two binary nodes are equal with their operands in
/// the written order.
fn same_operands(a: &Binary, b: &Binary) -> bool {
    same_up_to_order(a.lhs(), b.lhs()) && same_up_to_order(a.rhs(), b.rhs())
}

/// Returns true if the two binary nodes are equal with the operands of one
/// node in the other order.
fn crossed_operands(a: &Binary, b: &Binary) -> bool {
    same_up_to_order(a.lhs(), b.rhs()) && same_up_to_order(a.rhs(), b.lhs())
}

/// Returns true if the two expressions are equal when the order of the
/// operands of a commutative operator is not important.
///
/// The operands of `+`, `*`, `min`, `max` and `==` can be in either order.
/// A comparison is equal to its mirror image: `x < y` and `y > x`. The
/// absolute value of a difference is equal to the absolute value of the
/// difference in the other order: `|x - y|` and `|y - x|`.
///
/// The function does not change the grouping of the operands: `(a + b) + c`
/// and `a + (b + c)` are not equal.
pub(crate) fn same_up_to_order(a: &Node, b: &Node) -> bool {
    if a == b {
        return true;
    }
    match (a, b) {
        (Node::Binary(a), Node::Binary(b)) if a.op == b.op => {
            same_operands(a, b) || (symmetric(a.op) && crossed_operands(a, b))
        }
        (Node::Binary(a), Node::Binary(b)) => mirrored(a.op, b.op) && crossed_operands(a, b),
        (Node::Unary(a), Node::Unary(b)) if a.op == b.op => {
            same_up_to_order(a.operand(), b.operand())
                || (a.op == UnaryOp::Abs && reversed_differences(a.operand(), b.operand()))
        }
        (Node::Piecewise(a), Node::Piecewise(b)) => {
            a.r#if.len() == b.r#if.len()
                && a.iter_branches().zip(b.iter_branches()).all(
                    |((a_body, a_condition), (b_body, b_condition))| {
                        same_up_to_order(a_body, b_body)
                            && same_up_to_order(a_condition, b_condition)
                    },
                )
                && same_up_to_order(a.else_branch(), b.else_branch())
        }
        (Node::Embed(a), Node::Embed(b)) => {
            a.selector == b.selector
                && a.entries
                    .iter()
                    .zip(&b.entries)
                    .all(|(a, b)| same_up_to_order(a, b))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn same(a: &str, b: &str) -> bool {
        same_up_to_order(&Node::try_from(a).unwrap(), &Node::try_from(b).unwrap())
    }

    #[test]
    fn operands_of_commutative_operators_can_be_in_either_order() {
        assert!(same("a + b", "b + a"));
        assert!(same("a * b", "b * a"));
        assert!(same("min(a, b)", "min(b, a)"));
        assert!(same("max(a, b)", "max(b, a)"));
        assert!(same("a == b", "b == a"));
        assert!(same("max(a + b, c)", "max(c, b + a)"));
    }

    #[test]
    fn operands_of_other_operators_keep_their_order() {
        assert!(!same("a - b", "b - a"));
        assert!(!same("a / b", "b / a"));
        assert!(!same("pow(a, b)", "pow(b, a)"));
        assert!(!same("a < b", "b < a"));
        assert!(!same("min(a, b)", "max(b, a)"));
    }

    #[test]
    fn comparison_is_equal_to_its_mirror_image() {
        assert!(same("a < b", "b > a"));
        assert!(same("a >= b", "b <= a"));
        assert!(!same("a < b", "b >= a"));
    }

    #[test]
    fn absolute_value_of_difference_ignores_the_order() {
        assert!(same("|a - b|", "|b - a|"));
        assert!(!same("|a - b|", "|b - c|"));
        assert!(!same("-(a - b)", "-(b - a)"));
    }

    #[test]
    fn grouping_is_important() {
        assert!(!same("(a + b) + c", "a + (b + c)"));
    }

    #[test]
    fn piecewise_functions_compare_arm_by_arm() {
        assert!(same(
            "{a + b if x > 0; otherwise c}",
            "{b + a if 0 < x; otherwise c}"
        ));
        assert!(!same(
            "{a if x > 0; otherwise c}",
            "{a if x > 0; b if x < 0; otherwise c}"
        ));
    }

    #[test]
    fn different_expressions_are_not_equal() {
        assert!(!same("a", "b"));
        assert!(!same("1", "2"));
        assert!(!same("a + b", "a * b"));
        assert!(!same("|a|", "-a"));
        assert!(!same("a + b", "a + c"));
        assert!(!same("a", "a + 0"));
        assert!(!same("a == b", "a <= b"));
        assert!(!same("|a - b|", "|b + a|"));
        assert!(!same("|a - b| - c", "|b - a| - d"));
    }

    #[test]
    fn nested_operands_can_be_in_either_order() {
        assert!(same("(a + b) * (c + d)", "(d + c) * (b + a)"));
        assert!(same("pow(a * b, c + d)", "pow(b * a, d + c)"));
        assert!(same("|a * b - c|", "|c - b * a|"));
        assert!(same("(a < b) == (c >= d)", "(d <= c) == (b > a)"));
        assert!(same("-(a + b)", "-(b + a)"));
    }

    /// Returns the expression with the operands of some commutative
    /// operators in the other order, some comparisons as their mirror
    /// images, and some absolute values of differences in the other order.
    fn reorder(n: &Node, rng: &mut crate::testing::Rng) -> Node {
        use crate::ast::{Piecewise, Unary};
        let change = rng.below(2) == 0;
        match n {
            Node::Const(_) | Node::Var(_) => n.clone(),
            Node::Embed(e) => crate::ast::Embed::new(
                e.selector().ident(),
                e.ty().clone(),
                e.entries().map(|(_, entry)| reorder(entry, rng)),
            )
            .expect("the entries keep their number and their types")
            .into(),
            Node::Unary(u) => {
                let reversed = u
                    .operand()
                    .as_binary()
                    .filter(|b| change && u.op == UnaryOp::Abs && b.op == BinaryOp::Sub)
                    .map(|b| Binary::sub(reorder(b.rhs(), rng), reorder(b.lhs(), rng)).into());
                let operand: Node = reversed.unwrap_or_else(|| reorder(u.operand(), rng));
                Unary::new(u.op, operand).into()
            }
            Node::Binary(b) => {
                let (l, r) = (reorder(b.lhs(), rng), reorder(b.rhs(), rng));
                let mirror = match b.op {
                    BinaryOp::Cmp(CmpOp::LessThan(e)) => Some(BinaryOp::Cmp(CmpOp::GreaterThan(e))),
                    BinaryOp::Cmp(CmpOp::GreaterThan(e)) => Some(BinaryOp::Cmp(CmpOp::LessThan(e))),
                    op if symmetric(op) => Some(op),
                    _ => None,
                };
                match mirror {
                    Some(op) if change => Binary::new(op, r, l).into(),
                    _ => Binary::new(b.op, l, r).into(),
                }
            }
            Node::Piecewise(p) => Piecewise::new(
                p.iter_branches()
                    .map(|(body, condition)| (reorder(body, rng), reorder(condition, rng)))
                    .collect(),
                reorder(p.else_branch(), rng),
            )
            .into(),
        }
    }

    /// Returns the random expressions for the tests: numeric expressions and
    /// comparisons.
    fn random_expressions() -> Vec<Node> {
        use crate::testing::{Operators, Rng, comparison, expressions};
        let mut rng = Rng(0xc0de);
        let comparisons = (0..500).map(|_| {
            let text = comparison(&mut rng, 3, Operators::Exact);
            Node::try_from(text.as_str()).unwrap()
        });
        expressions(0xe9a1, 2500, 4, Operators::Exact)
            .into_iter()
            .chain(comparisons)
            .collect()
    }

    #[test]
    fn reordered_random_expressions_are_equal_and_have_the_same_values() {
        use crate::testing::{Rng, difference};
        let mut rng = Rng(0x0dd5);
        let mut reordered = 0;
        for n in random_expressions() {
            let other = reorder(&n, &mut rng);
            assert!(same_up_to_order(&n, &other), "`{n}` and `{other}`");
            assert!(same_up_to_order(&other, &n), "`{other}` and `{n}`");
            assert_eq!(difference(&n, &other), None);
            assert_eq!(difference(&other, &n), None);
            reordered += usize::from(n != other);
        }
        // Most expressions must change, or the test checks nothing.
        assert!(reordered > 1500, "only {reordered} expressions changed");
    }

    #[test]
    fn random_expression_with_one_different_leaf_is_not_equal() {
        use crate::testing::Rng;
        let mut rng = Rng(0x1eaf);
        for n in random_expressions() {
            let leaves = n.iter().filter(|n| n.children().next().is_none()).count();
            let target = rng.below(leaves);
            let mut index = 0;
            let mut changed = reorder(&n, &mut rng);
            changed.walk_mut(crate::ast::Order::Pre, &mut |n| {
                if n.children().next().is_none() {
                    if index == target {
                        *n = Node::var("other");
                    }
                    index += 1;
                }
            });
            assert!(!same_up_to_order(&n, &changed), "`{n}` and `{changed}`");
            assert!(!same_up_to_order(&changed, &n), "`{changed}` and `{n}`");
        }
    }

    /// Two expressions that the function reports as equal must have the same
    /// values. The test compares each pair of a set of small expressions,
    /// so that many pairs are equal.
    #[test]
    fn equal_pairs_of_random_expressions_have_the_same_values() {
        use crate::testing::{Rng, difference};
        /// Returns the text of a small random expression. The expressions
        /// use two variables and few operators, so that many pairs differ
        /// only in the order of their operands.
        fn small(rng: &mut Rng, depth: u32) -> String {
            if depth == 0 || rng.below(4) == 0 {
                return rng.pick(&["a", "b", "1"]).to_string();
            }
            let (l, r) = (small(rng, depth - 1), small(rng, depth - 1));
            match rng.below(9) {
                0 => format!("({l} + {r})"),
                1 => format!("({l} * {r})"),
                2 => format!("({l} - {r})"),
                3 => format!("({l} / {r})"),
                4 => format!("min({l}, {r})"),
                5 => format!("max({l}, {r})"),
                6 => format!("|{l} - {r}|"),
                7 => format!("({l} {} {r})", rng.pick(&["<", ">", "<=", ">=", "=="])),
                _ => format!("pow({l}, {r})"),
            }
        }
        let mut rng = Rng(0x9a12);
        let small: Vec<Node> = (0..3000)
            .filter_map(|_| Node::try_from(small(&mut rng, 2).as_str()).ok())
            // A comparison of comparisons has no type, so it has no value.
            .filter(|n| crate::ast::typecheck(n).is_ok())
            .collect();
        let mut equal_pairs = 0;
        for (i, a) in small.iter().enumerate() {
            for b in &small[i + 1..] {
                if a != b && same_up_to_order(a, b) && !a.has_plus_or_minus() {
                    assert_eq!(difference(a, b), None);
                    assert_eq!(difference(b, a), None);
                    equal_pairs += 1;
                }
            }
        }
        assert!(equal_pairs > 30, "only {equal_pairs} pairs are equal");
    }
}

//! Binding powers for printing expressions.
//!
//! A node with a higher binding power binds more tightly. The printer puts
//! an operand in parentheses if its binding power is less than the binding
//! power of its position.

/// The binding power of a comparison.
pub(crate) const COMPARISON: usize = 1;
/// The binding power of an addition, a subtraction or a `±`.
pub(crate) const SUM: usize = 2;
/// The binding power of a multiplication or a division.
pub(crate) const PRODUCT: usize = 3;
/// The binding power of a negation.
pub(crate) const NEGATION: usize = 4;
/// The binding power of a node that never needs parentheses, such as a
/// variable or a function call.
pub(crate) const ATOM: usize = 5;

/// Returns `text` in parentheses if `power` is less than `min_power`.
pub(crate) fn parenthesize(text: String, power: usize, min_power: Option<usize>) -> String {
    if min_power.is_some_and(|min| power < min) {
        format!("({text})")
    } else {
        text
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::Node;

    /// Checks that the text of the parsed expression is `expected`, and that
    /// the text parses to the same expression.
    #[track_caller]
    fn check(input: &str, expected: &str) {
        let n = Node::try_from(input).unwrap();
        assert_eq!(n.to_string(), expected);
        assert_eq!(Node::try_from(n.to_string().as_str()).unwrap(), n);
    }

    #[test]
    fn negation_of_compound_operand_has_parentheses() {
        check("-(x + 3)", "-(x + 3)");
        check("-(a * b)", "-(a * b)");
        check("-(a / b)", "-(a / b)");
        check("-(a - b)", "-(a - b)");
        check("-(a < b)", "-(a < b)");
    }

    #[test]
    fn negation_of_simple_operand_has_no_parentheses() {
        check("-x", "-x");
        check("--x", "--x");
        check("-(2x)", "-2x");
        check("-pow(x, 2)", "-pow(x, 2)");
        check("-|x|", "-|x|");
    }

    #[test]
    fn right_operand_with_equal_binding_power_has_parentheses() {
        check("a - (b - c)", "a - (b - c)");
        check("a - (b + c)", "a - (b + c)");
        check("a + (b + c)", "a + (b + c)");
        check("a / (b * c)", "a / (b * c)");
        check("a / (b / c)", "a / (b / c)");
    }

    #[test]
    fn left_operand_with_equal_binding_power_has_no_parentheses() {
        check("(a - b) - c", "a - b - c");
        check("(a / b) / c", "a / b / c");
        check("(a + b) - c", "a + b - c");
    }

    #[test]
    fn operand_with_lower_binding_power_has_parentheses() {
        check("2 * (x + 1)", "2 * (x + 1)");
        check("(a + b) * c", "(a + b) * c");
        check("(a + b) / (c - d)", "(a + b) / (c - d)");
        check("(a < b) == c", "a < b == c");
        check("a == (b < c)", "a == (b < c)");
    }

    #[test]
    fn negated_left_operand_has_no_parentheses() {
        check("(-a) * b", "-a * b");
        check("(-a) - b", "-a - b");
    }

    #[test]
    fn negated_right_operand_has_parentheses() {
        check("a * (-b)", "a * (-b)");
        check("a - (-b)", "a - (-b)");
        check("a - --b", "a - (--b)");
    }

    #[test]
    fn coefficient_and_variable_print_together() {
        check("2x", "2x");
        check("y / 2x", "y / 2x");
        check("2x * y", "2x * y");
        check("2 * (x * y)", "2 * (x * y)");
    }

    #[test]
    fn function_operands_have_no_parentheses() {
        check("pow(x + 1, 2)", "pow(x + 1, 2)");
        check("max(a - b, -c)", "max(a - b, -c)");
        check("|a - b|", "|a - b|");
    }
}

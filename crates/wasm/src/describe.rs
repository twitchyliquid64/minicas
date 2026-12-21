//! The report on one expression: its type, its variables, its tree and its
//! simplified, factorised and expanded forms.

use crate::Json;
use crate::value::{Part, eval_error, parse, value};
use minicas_core::ast::{Node, fold, typecheck};
use minicas_crs::{RuleSet, SimplifyError, expand, simplify_with};
use std::collections::BTreeSet;

/// Parses the expression and returns a report on it, as JSON.
///
/// The report has these members:
///
/// - `ok`: true. If the text is not an expression, `ok` is false and `error`
///   is `{part, kind, message}`.
/// - `input`: the expression, as minicas prints it.
/// - `type`: `"rational"`, `"bool"`, the text of an enumeration type such
///   as `"enum {Yes, No}"`, or null if the type is not known.
/// - `typeError`: the message of the type error, or null.
/// - `variables`: the names of the variables, in alphabetical order. The
///   selector of an embedding is a variable.
/// - `tree`: the tree of the expression. Each node is
///   `{kind, label, children}`.
/// - `simplified` and `factored`: the result of `simplify_with` with
///   [RuleSet::Default] and [RuleSet::All]. Each is `{text}`, or
///   `{error}` if the simplification fails.
/// - `expanded`: the result of `expand`, which multiplies out the products
///   of sums. It is `{text}`, or `{error}` if the expansion fails.
/// - `folded`: the result of constant folding, as `{text, errors}`.
/// - `values`: if the expression has no variables, its values. Each value
///   is `{text, approx}`. An expression with `±` can have two values.
/// - `valueError`: the message of the evaluation error, or null.
///
/// ```
/// let report = minicas_wasm::describe("2x + 3x").to_string();
/// assert!(report.contains(r#""simplified":{"text":"5x"}"#));
/// ```
pub fn describe(input: &str) -> Json {
    let n = match parse(Part::Expression, input) {
        Ok(n) => n,
        Err(report) => return report,
    };

    let variables: BTreeSet<&str> = n.variables().map(|v| v.ident()).collect();
    let (values, value_error) = if variables.is_empty() {
        match n
            .eval(&())
            .and_then(|values| values.collect::<Result<Vec<_>, _>>())
        {
            Ok(values) => (Json::array(values.iter().map(value)), Json::Null),
            Err(e) => (Json::Null, eval_error(&e)),
        }
    } else {
        (Json::Null, Json::Null)
    };

    Json::object([
        ("ok", true.into()),
        ("input", n.to_string().into()),
        ("type", n.returns().map(|ty| ty.to_string()).into()),
        (
            "typeError",
            typecheck(&n).err().map(|e| e.to_string()).into(),
        ),
        ("variables", Json::array(variables.iter().copied())),
        ("tree", tree(&n)),
        (
            "simplified",
            rewritten(&n, |n| simplify_with(n, RuleSet::Default)),
        ),
        (
            "factored",
            rewritten(&n, |n| simplify_with(n, RuleSet::All)),
        ),
        ("expanded", rewritten(&n, expand)),
        ("folded", folded(&n)),
        ("values", values),
        ("valueError", value_error),
    ])
}

/// Returns the expression after the operation, as `{text}`, or `{error}`
/// if the operation fails.
fn rewritten(n: &Node, operation: impl Fn(&mut Node) -> Result<(), SimplifyError>) -> Json {
    let mut n = n.clone();
    match operation(&mut n) {
        Ok(()) => Json::object([("text", n.to_string().into())]),
        Err(e) => Json::object([("error", e.to_string().into())]),
    }
}

/// Returns the expression after constant folding, as `{text, errors}`.
/// `errors` holds the message of each constant subexpression that has no
/// value.
fn folded(n: &Node) -> Json {
    let mut n = n.clone();
    let errors = match fold(&mut n) {
        Ok(()) => Json::array(Vec::<String>::new()),
        Err(e) => Json::array(e.errors().map(|e| e.to_string())),
    };
    Json::object([("text", n.to_string().into()), ("errors", errors)])
}

/// Returns the tree of the expression. Each node is `{kind, label,
/// children}`. A branch of a piecewise function is a node of kind
/// `"branch"`, with the value and then the condition as its children. An
/// embedding has the name of its selector as its label. Each of its
/// children is a node of kind `"entry"`, with the name of the variant as
/// its label and the expression of the entry as its child.
pub(crate) fn tree(n: &Node) -> Json {
    let (kind, label, children) = match n {
        Node::Const(c) => ("constant", c.value().to_string(), Vec::new()),
        Node::Var(v) => ("variable", v.ident().to_owned(), Vec::new()),
        Node::Unary(u) => ("unary", u.op().to_string(), vec![tree(u.operand())]),
        Node::Binary(b) => (
            "binary",
            b.op().to_string(),
            vec![tree(b.lhs()), tree(b.rhs())],
        ),
        Node::Embed(e) => (
            "embedding",
            e.selector().ident().to_owned(),
            e.entries()
                .map(|(variant, entry)| {
                    Json::object([
                        ("kind", "entry".into()),
                        ("label", variant.name().into()),
                        ("children", Json::Array(vec![tree(entry)])),
                    ])
                })
                .collect(),
        ),
        Node::Piecewise(p) => {
            let branches = p.iter_branches().map(|(value, condition)| {
                Json::object([
                    ("kind", "branch".into()),
                    ("label", "if".into()),
                    ("children", Json::Array(vec![tree(value), tree(condition)])),
                ])
            });
            let otherwise = Json::object([
                ("kind", "branch".into()),
                ("label", "otherwise".into()),
                ("children", Json::Array(vec![tree(p.else_branch())])),
            ]);
            let children = branches.chain(std::iter::once(otherwise)).collect();
            return Json::object([
                ("kind", "piecewise".into()),
                ("label", "piecewise".into()),
                ("children", Json::Array(children)),
            ]);
        }
    };
    Json::object([
        ("kind", kind.into()),
        ("label", label.into()),
        ("children", Json::Array(children)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_constant_expression_has_its_value() {
        let report = describe("1/3 + 1/6").to_string();
        assert!(
            report.contains(r#""values":[{"text":"1/2","approx":0.5}]"#),
            "{report}"
        );
        assert!(report.contains(r#""variables":[]"#), "{report}");
    }

    #[test]
    fn report_has_the_simplified_factorised_and_expanded_forms() {
        let report = describe("(x + 1) * (x - 1) + y * z + z").to_string();
        assert!(
            report.contains(r#""simplified":{"text":"(x + 1) * (x - 1) + y * z + z"}"#),
            "{report}"
        );
        assert!(
            report.contains(r#""factored":{"text":"(x + 1) * (x - 1) + (y + 1) * z"}"#),
            "{report}"
        );
        assert!(
            report.contains(r#""expanded":{"text":"pow(x, 2) - 1 + y * z + z"}"#),
            "{report}"
        );
    }

    #[test]
    fn plus_or_minus_has_two_values() {
        let report = describe("3 ± 1").to_string();
        assert!(report.contains(r#""text":"4""#), "{report}");
        assert!(report.contains(r#""text":"2""#), "{report}");
    }

    #[test]
    fn variables_are_listed_once_in_order() {
        let report = describe("y * x + x").to_string();
        assert!(report.contains(r#""variables":["x","y"]"#), "{report}");
        assert!(report.contains(r#""values":null"#), "{report}");
    }

    #[test]
    fn factored_uses_all_rules() {
        let report = describe("a * x + b * x").to_string();
        assert!(
            report.contains(r#""factored":{"text":"(a + b) * x"}"#),
            "{report}"
        );
    }

    #[test]
    fn folding_reports_each_error() {
        let report = describe("x + 1/0 + 2/0").to_string();
        assert!(
            report.contains(r#""errors":["division by zero","division by zero"]"#),
            "{report}"
        );
    }

    #[test]
    fn a_type_error_is_reported() {
        let report = describe("1 + (2 < 3)").to_string();
        assert!(report.contains(r#""typeError":"operator"#), "{report}");
    }

    #[test]
    fn a_piecewise_tree_has_branches() {
        let report = describe("{x if x > 0; otherwise 0}").to_string();
        assert!(report.contains(r#""kind":"piecewise""#), "{report}");
        assert!(report.contains(r#""label":"otherwise""#), "{report}");
    }

    #[test]
    fn an_embedding_tree_has_entries() {
        let report = describe("a[Yes: 2x, No: 1] + 1").to_string();
        assert!(
            report.contains(
                r#"{"kind":"embedding","label":"a","children":[{"kind":"entry","label":"Yes""#
            ),
            "{report}"
        );
        assert!(report.contains(r#""variables":["a","x"]"#), "{report}");
        assert!(report.contains(r#""type":"rational""#), "{report}");
        assert!(report.contains(r#""values":null"#), "{report}");
    }

    #[test]
    fn an_invalid_embedding_is_a_parse_error() {
        let report = describe("a[Yes: 1, Yes: 2]").to_string();
        assert!(report.contains(r#""kind":"embedding""#), "{report}");
        assert!(
            report.contains("two variants with the name Yes"),
            "{report}"
        );
    }

    #[test]
    fn text_that_is_not_an_expression_is_an_error() {
        let report = describe("2 +").to_string();
        assert!(report.starts_with(r#"{"ok":false,"error":{"#), "{report}");
    }
}

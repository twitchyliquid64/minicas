//! The rearrangement of an equation to make a variable its subject.

use crate::Json;
use crate::value::{Part, failure, parse};
use minicas_core::ast::{Node, RaiseError, make_subject};
use minicas_crs::simplify;

/// Rearranges the equation to make the variable its subject, and returns
/// the result as JSON.
///
/// `equation` is two expressions with `=` between them, such as
/// `y = 3x + 2`. The variable can be on either side. If it is on both
/// sides, the rearrangement first simplifies the difference of the two
/// sides, which can combine the terms that contain the variable.
///
/// The report is `{ok, subject, result, simplified}`: the name of the
/// variable, the expression for the variable, and that expression after
/// [simplify]. If the rearrangement fails, `ok` is false and `error` is
/// `{part, message}`. `part` is `"equation"`, `"target"` or
/// `"rearrangement"`.
///
/// ```
/// let report = minicas_wasm::rearrange("y = 3x + 2", "x").to_string();
/// assert!(report.contains(r#""result":"(y - 2) / 3""#));
/// ```
pub fn rearrange(equation: &str, target: &str) -> Json {
    match subject(equation, target) {
        Ok((target, result)) => {
            let mut simplified = result.clone();
            let simplified = match simplify(&mut simplified) {
                Ok(()) => simplified.to_string().into(),
                // The unsimplified result is still correct.
                Err(_) => Json::Null,
            };
            Json::object([
                ("ok", true.into()),
                ("subject", target.into()),
                ("result", result.to_string().into()),
                ("simplified", simplified),
            ])
        }
        Err(report) => report,
    }
}

/// Returns the name of the target and the expression for it.
fn subject(equation: &str, target: &str) -> Result<(String, Node), Json> {
    let (lhs, rhs) = split(equation).ok_or_else(|| {
        failure(
            Part::Equation,
            "the equation must have exactly one `=` between two expressions",
        )
    })?;
    let (lhs, rhs) = (parse(Part::Equation, lhs)?, parse(Part::Equation, rhs)?);
    let target = parse(Part::Target, target)?;
    let name = target
        .as_var()
        .map(|v| v.ident().to_owned())
        .ok_or_else(|| failure(Part::Target, format!("`{target}` is not a variable")))?;

    let contains = |n: &Node| n.iter().any(|sub| *sub == target);
    let (mut result, raised) = match (contains(&lhs), contains(&rhs)) {
        (false, _) => (lhs, rhs),
        (true, false) => (rhs, lhs),
        (true, true) => {
            let mut difference = rhs - lhs;
            simplify(&mut difference).map_err(|e| failure(Part::Rearrangement, e))?;
            (Node::constant(0), difference)
        }
    };
    make_subject(&mut result, &raised, &target).map_err(|e| match e {
        RaiseError::TargetNotFound => failure(
            Part::Target,
            format!("`{name}` does not occur in the equation"),
        ),
        e => failure(Part::Rearrangement, e),
    })?;
    Ok((name, result))
}

/// Splits the equation at its one `=`. A `=` that is part of `==`, `<=`,
/// `>=` or `!=` is a comparison, not the `=` of the equation. Returns None
/// if the equation does not have exactly one `=`.
fn split(equation: &str) -> Option<(&str, &str)> {
    let bytes = equation.as_bytes();
    let mut equals = bytes.iter().enumerate().filter(|&(i, &b)| {
        let before = i.checked_sub(1).map(|j| bytes[j]);
        let after = bytes.get(i + 1).copied();
        b == b'=' && !matches!(before, Some(b'=' | b'<' | b'>' | b'!')) && after != Some(b'=')
    });
    match (equals.next(), equals.next()) {
        (Some((i, _)), None) => Some((&equation[..i], &equation[i + 1..])),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_target_can_be_on_the_left() {
        let report = rearrange("3x + 2 = y", "x").to_string();
        assert!(report.contains(r#""result":"(y - 2) / 3""#), "{report}");
    }

    #[test]
    fn the_target_on_both_sides_is_collected_first() {
        let report = rearrange("2x + 1 = x + 5", "x").to_string();
        assert!(report.contains(r#""simplified":"4""#), "{report}");
    }

    #[test]
    fn a_comparison_is_not_the_equals_sign() {
        assert_eq!(
            split("y = {1 if x >= 0; otherwise 2}"),
            Some(("y ", " {1 if x >= 0; otherwise 2}"))
        );
        assert_eq!(split("a == b"), None);
        assert_eq!(split("a = b = c"), None);
    }

    #[test]
    fn a_missing_target_is_an_error() {
        let report = rearrange("y = 2x", "z").to_string();
        assert!(
            report.contains("`z` does not occur in the equation"),
            "{report}"
        );
    }

    #[test]
    fn the_target_must_be_a_variable() {
        let report = rearrange("y = 2x", "2x").to_string();
        assert!(report.contains(r#""part":"target""#), "{report}");
    }
}

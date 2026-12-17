//! The evaluation of an expression with values or intervals for its
//! variables.

use crate::Json;
use crate::value::{Part, failure, parse, value};
use minicas_core::TyValue;
use minicas_core::ast::Node;

/// The value that an assignment gives to a variable.
#[derive(Debug, Clone, PartialEq)]
enum Assigned {
    /// One value.
    Point(TyValue),
    /// All values from the low bound to the high bound.
    Interval(TyValue, TyValue),
}

impl Assigned {
    /// Returns the value as an interval. A point is an interval with equal
    /// bounds.
    fn interval(&self) -> (TyValue, TyValue) {
        match self {
            Self::Point(v) => (v.clone(), v.clone()),
            Self::Interval(low, high) => (low.clone(), high.clone()),
        }
    }
}

/// Evaluates the expression with the values of the variables, and returns
/// the result as JSON.
///
/// `assignments` gives one variable in each item, as `name = value`. A
/// comma, a semicolon or a new line separates the items. A value is a
/// constant expression, such as `3`, `-1/2`, `0.25` or `true`. A value
/// `low..high` is an interval.
///
/// If no variable has an interval, the report is `{ok, mode: "values",
/// values}`, and each value is `{text, approx}`. An expression with `±`
/// can have two values. If a variable has an interval, the evaluation uses
/// interval arithmetic. The report is then `{ok, mode: "intervals",
/// intervals}`, and each interval is `{low, high}`.
///
/// If the evaluation fails, `ok` is false and `error` is `{part,
/// message}`. `part` is `"expression"`, `"variables"` or `"evaluation"`.
///
/// ```
/// let report = minicas_wasm::evaluate("x * y", "x = 3, y = 1/2").to_string();
/// assert!(report.contains(r#""values":[{"text":"3/2","approx":1.5}]"#));
/// ```
pub fn evaluate(input: &str, assignments: &str) -> Json {
    let n = match parse(Part::Expression, input) {
        Ok(n) => n,
        Err(report) => return report,
    };
    let assignments = match assignments
        .split([',', ';', '\n'])
        .map(str::trim)
        .filter(|item| !item.is_empty())
        .map(assignment)
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(assignments) => assignments,
        Err(report) => return report,
    };

    // The values of the variables, or None if a variable has an interval.
    let points: Option<Vec<(&str, TyValue)>> = assignments
        .iter()
        .map(|(name, a)| match a {
            Assigned::Point(v) => Some((name.as_str(), v.clone())),
            Assigned::Interval(..) => None,
        })
        .collect();

    match points {
        Some(context) => {
            match n
                .eval(&context)
                .and_then(|values| values.collect::<Result<Vec<_>, _>>())
            {
                Ok(values) => Json::object([
                    ("ok", true.into()),
                    ("mode", "values".into()),
                    ("values", Json::array(values.iter().map(value))),
                ]),
                Err(e) => failure(Part::Evaluation, e),
            }
        }
        None => {
            let context: Vec<(&str, (TyValue, TyValue))> = assignments
                .iter()
                .map(|(name, a)| (name.as_str(), a.interval()))
                .collect();
            match n
                .eval_interval(&context)
                .and_then(|intervals| intervals.collect::<Result<Vec<_>, _>>())
            {
                Ok(intervals) => Json::object([
                    ("ok", true.into()),
                    ("mode", "intervals".into()),
                    (
                        "intervals",
                        Json::array(intervals.iter().map(|(low, high)| {
                            Json::object([("low", value(low)), ("high", value(high))])
                        })),
                    ),
                ]),
                Err(e) => failure(Part::Evaluation, e),
            }
        }
    }
}

/// Parses one assignment, `name = value` or `name = low..high`.
fn assignment(item: &str) -> Result<(String, Assigned), Json> {
    let (name, assigned) = item
        .split_once('=')
        .ok_or_else(|| failure(Part::Variables, format!("`{item}` is not `name = value`")))?;
    let name = match parse(Part::Variables, name)? {
        Node::Var(v) => v.ident().to_owned(),
        other => {
            return Err(failure(
                Part::Variables,
                format!("`{other}` is not a variable name"),
            ));
        }
    };
    let assigned = match assigned.split_once("..") {
        Some((low, high)) => Assigned::Interval(constant(&name, low)?, constant(&name, high)?),
        None => Assigned::Point(constant(&name, assigned)?),
    };
    Ok((name, assigned))
}

/// Parses and evaluates a constant expression for the value of a variable.
fn constant(name: &str, text: &str) -> Result<TyValue, Json> {
    parse(Part::Variables, text)?
        .finite_eval(&())
        .map_err(|e| failure(Part::Variables, format!("the value of `{name}`: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_can_be_fractions_and_decimals() {
        let report = evaluate("a + b", "a = 1/4; b = 0.5").to_string();
        assert!(
            report.contains(r#""values":[{"text":"3/4","approx":0.75}]"#),
            "{report}"
        );
    }

    #[test]
    fn plus_or_minus_gives_two_values() {
        let report = evaluate("x ± 1", "x = 5").to_string();
        assert!(report.contains(r#"{"text":"6","approx":6}"#), "{report}");
        assert!(report.contains(r#"{"text":"4","approx":4}"#), "{report}");
    }

    #[test]
    fn booleans_are_values() {
        let report = evaluate("{1 if p; otherwise 2}", "p = false").to_string();
        assert!(
            report.contains(r#""values":[{"text":"2","approx":2}]"#),
            "{report}"
        );
    }

    #[test]
    fn an_interval_uses_interval_arithmetic() {
        let report = evaluate("x - 2y", "x = 1..2, y = 5").to_string();
        assert!(report.contains(r#""mode":"intervals""#), "{report}");
        assert!(
            report.contains(r#""low":{"text":"-9","approx":-9}"#),
            "{report}"
        );
        assert!(
            report.contains(r#""high":{"text":"-8","approx":-8}"#),
            "{report}"
        );
    }

    #[test]
    fn a_missing_variable_is_an_evaluation_error() {
        let report = evaluate("x + y", "x = 1").to_string();
        assert!(report.contains(r#""part":"evaluation""#), "{report}");
        assert!(report.contains("unknown variable `y`"), "{report}");
    }

    #[test]
    fn an_assignment_needs_an_equals_sign() {
        let report = evaluate("x", "x 1").to_string();
        assert!(report.contains(r#""part":"variables""#), "{report}");
    }

    #[test]
    fn a_value_must_be_constant() {
        let report = evaluate("x", "x = y").to_string();
        assert!(report.contains("the value of `x`"), "{report}");
    }
}

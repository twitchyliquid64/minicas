//! Converts values and errors to JSON.

use crate::Json;
use minicas_core::TyValue;
use minicas_core::ast::{EvalError, Node, ParseError};
use num_traits::ToPrimitive;

/// The part of a request that an error is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Part {
    /// The expression to describe or evaluate.
    Expression,
    /// The values of the variables of an evaluation.
    Variables,
    /// The evaluation itself.
    Evaluation,
    /// The equation to rearrange.
    Equation,
    /// The variable to make the subject of the equation.
    Target,
    /// The rearrangement itself.
    Rearrangement,
}

impl Part {
    /// Returns the name of the part in JSON.
    fn name(self) -> &'static str {
        match self {
            Self::Expression => "expression",
            Self::Variables => "variables",
            Self::Evaluation => "evaluation",
            Self::Equation => "equation",
            Self::Target => "target",
            Self::Rearrangement => "rearrangement",
        }
    }
}

/// Returns the value as `{text, approx}`. `approx` is the nearest `f64` to
/// a rational value, and null for a boolean value and for a variant of an
/// enumeration.
pub(crate) fn value(v: &TyValue) -> Json {
    let approx = match v {
        TyValue::Rational(r) => r.to_f64().into(),
        TyValue::Bool(_) | TyValue::Variant(_) => Json::Null,
    };
    Json::object([("text", v.to_string().into()), ("approx", approx)])
}

/// Returns the message of an evaluation error.
pub(crate) fn eval_error(e: &EvalError) -> Json {
    e.to_string().into()
}

/// Returns a report with `ok` false and the error as `{part, message}`.
pub(crate) fn failure(part: Part, message: impl std::fmt::Display) -> Json {
    Json::object([
        ("ok", false.into()),
        (
            "error",
            Json::object([
                ("part", part.name().into()),
                ("message", message.to_string().into()),
            ]),
        ),
    ])
}

/// Parses the text as an expression. The error is a report with `ok`
/// false, and the error is `{part, kind, message}`. `kind` is `"syntax"`,
/// `"trailing"`, `"operator"`, `"number"` or `"embedding"`.
pub(crate) fn parse(part: Part, input: &str) -> Result<Node, Json> {
    input.trim().parse().map_err(|e: ParseError| {
        let kind = match e {
            ParseError::Syntax(_) => "syntax",
            ParseError::TrailingInput(_) => "trailing",
            ParseError::UnknownOperator(_) => "operator",
            ParseError::InvalidNumber(_) => "number",
            ParseError::Enum(_) | ParseError::Embed(_) => "embedding",
        };
        Json::object([
            ("ok", false.into()),
            (
                "error",
                Json::object([
                    ("part", part.name().into()),
                    ("kind", kind.into()),
                    ("message", e.to_string().into()),
                ]),
            ),
        ])
    })
}

//! Checks rewrites by evaluation.
//!
//! A rewrite is correct if the result has the same values as the original
//! expression. The check evaluates the two expressions at sample points and
//! compares the values. A sample point gives a value to each variable. A
//! variable that selects the entry of an embedding gets a variant of the
//! enumeration type of the embedding.
//!
//! A rewrite can extend the domain of an expression: `a / a` is not defined
//! for `a = 0`, but its rewrite `1` is. The check skips the points where the
//! original expression is not defined. The rewrite must be defined at all
//! other points.

use minicas_core::ast::Node;
use minicas_core::{EnumTy, Ty, TyValue};
use num::{BigInt, BigRational, ToPrimitive};
use std::collections::BTreeMap;

/// The values that a variable takes at the sample points, as numerator and
/// denominator. The values include zero, negative values and fractions,
/// because many rewrites fail only for these values.
const SAMPLES: &[(i64, i64)] = &[
    (-3, 1),
    (-2, 1),
    (-1, 1),
    (-1, 2),
    (0, 1),
    (1, 3),
    (1, 1),
    (2, 1),
    (5, 2),
    (3, 1),
    (7, 1),
];

/// The maximum number of sample points for one pair of expressions. If the
/// expressions have more combinations of sample values, the check uses a
/// spread of them.
const MAX_POINTS: usize = 400;

/// The relative tolerance for a comparison of two values. A root that is not
/// exact has an `f64` value, so values can differ by a rounding error.
const TOLERANCE: f64 = 1e-9;

/// A value of an expression at a sample point.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Value {
    Number(f64),
    Bool(bool),
    /// The position of a variant in its enumeration type.
    Variant(usize),
}

impl Value {
    /// Returns true if the two values are equal within [TOLERANCE].
    fn approx_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Number(a), Self::Number(b)) => {
                (a - b).abs() <= TOLERANCE * a.abs().max(b.abs()).max(1.0)
            }
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Variant(a), Self::Variant(b)) => a == b,
            _ => false,
        }
    }
}

impl From<TyValue> for Value {
    fn from(v: TyValue) -> Self {
        match v {
            TyValue::Rational(r) => Self::Number(r.to_f64().unwrap_or(f64::NAN)),
            TyValue::Bool(b) => Self::Bool(b),
            TyValue::Variant(v) => Self::Variant(v.index()),
        }
    }
}

/// Returns the names of the variables in the expressions, in order. A
/// variable that selects the entry of an embedding has the enumeration type
/// of the embedding.
fn variables<'a>(nodes: impl IntoIterator<Item = &'a Node>) -> Vec<(String, Option<EnumTy>)> {
    nodes
        .into_iter()
        .flat_map(Node::variables)
        .fold(BTreeMap::new(), |mut types, v| {
            let ty = match v.returns() {
                Some(Ty::Enum(ty)) => Some(ty),
                _ => None,
            };
            let known: &mut Option<EnumTy> = types.entry(v.ident().to_string()).or_default();
            *known = known.take().or(ty);
            types
        })
        .into_iter()
        .collect()
}

/// Returns the sample points for the variables.
fn points(variables: &[(String, Option<EnumTy>)]) -> impl Iterator<Item = Vec<TyValue>> {
    let base = SAMPLES.len();
    let total = u32::try_from(variables.len())
        .ok()
        .and_then(|c| base.checked_pow(c))
        .unwrap_or(usize::MAX);
    // Use each combination if there are few of them. Otherwise use a spread
    // of them: the multiplier is a prime, so the indices are well mixed.
    let indices: Box<dyn Iterator<Item = usize>> = if total <= MAX_POINTS {
        Box::new(0..total)
    } else {
        Box::new((0..MAX_POINTS).map(move |k| k.wrapping_mul(2_654_435_761) % total))
    };
    indices.map(move |index| {
        variables
            .iter()
            .scan(index, |rest, (_, ty)| {
                let choice = *rest % base;
                *rest /= base;
                Some(match ty {
                    Some(ty) => ty
                        .variant_at(choice % ty.len())
                        .expect("the position is less than the number of variants")
                        .into(),
                    None => {
                        let (numer, denom) = SAMPLES[choice];
                        BigRational::new(BigInt::from(numer), BigInt::from(denom)).into()
                    }
                })
            })
            .collect()
    })
}

/// Returns the set of values of the expression at the sample point, in
/// order, or `None` if the expression is not defined at the point. The set
/// has no duplicates: `a ± 0` has the one value `a`.
fn values(n: &Node, ctx: &Vec<(&str, TyValue)>) -> Option<Vec<Value>> {
    let mut values = n
        .eval(ctx)
        .ok()?
        .map(|v| v.map(Value::from))
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    values.sort_by(|a, b| match (a, b) {
        (Value::Number(a), Value::Number(b)) => a.total_cmp(b),
        (a, b) => format!("{a:?}").cmp(&format!("{b:?}")),
    });
    values.dedup_by(|a, b| a.approx_eq(b));
    Some(values)
}

/// An error from [check_equivalent].
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum CheckError {
    /// The values differ at a sample point, or `to` is not defined at a
    /// point where `from` is defined. The string describes the point.
    Differ(String),
    /// `from` is not defined at any sample point, so the check proves
    /// nothing.
    NeverDefined(String),
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Differ(s) | Self::NeverDefined(s) => f.write_str(s),
        }
    }
}

/// Checks that `to` has the same values as `from` at each sample point where
/// `from` is defined.
///
/// # Errors
///
/// Returns [CheckError::Differ] for the first point where the values differ,
/// or where `to` is not defined. Returns [CheckError::NeverDefined] if
/// `from` is not defined at any sample point.
pub(crate) fn check_equivalent(from: &Node, to: &Node) -> Result<(), CheckError> {
    let names = variables([from, to]);
    let mut defined = 0;
    for point in points(&names) {
        let ctx: Vec<(&str, TyValue)> = names
            .iter()
            .map(|(name, _)| name.as_str())
            .zip(point)
            .collect();
        let Some(expected) = values(from, &ctx) else {
            continue;
        };
        defined += 1;
        let got = values(to, &ctx);
        let same = got.as_ref().is_some_and(|got| {
            got.len() == expected.len() && got.iter().zip(&expected).all(|(g, e)| g.approx_eq(e))
        });
        if !same {
            let point: Vec<String> = ctx
                .iter()
                .map(|(name, v)| format!("{name} = {v}"))
                .collect();
            return Err(CheckError::Differ(format!(
                "`{from}` and `{to}` differ at [{}]: {expected:?} and {got:?}",
                point.join(", ")
            )));
        }
    }
    if defined == 0 {
        return Err(CheckError::NeverDefined(format!(
            "`{from}` is not defined at any sample point"
        )));
    }
    Ok(())
}

#[test]
fn check_accepts_equivalent_expressions() {
    let check = |a: &str, b: &str| {
        check_equivalent(&Node::try_from(a).unwrap(), &Node::try_from(b).unwrap())
    };
    assert_eq!(check("a + a", "2a"), Ok(()));
    assert_eq!(check("a / a", "1"), Ok(()));
    assert_eq!(check("sqrt(pow(a, 2))", "|a|"), Ok(()));
    assert_eq!(check("x ± 1", "x ± 1"), Ok(()));
    assert_eq!(check("a < b", "b > a"), Ok(()));
    assert_eq!(check("s[Yes: a + a, No: 1]", "s[Yes: 2a, No: 1]"), Ok(()));
}

#[test]
fn check_rejects_different_expressions() {
    let check = |a: &str, b: &str| {
        check_equivalent(&Node::try_from(a).unwrap(), &Node::try_from(b).unwrap())
    };
    assert!(check("1 / (1 / a)", "1 / a").is_err());
    assert!(check("root(pow(b, 3), 3)", "|b|").is_err());
    assert!(check("a - b", "b - a").is_err());
    assert!(check("s[Yes: a, No: 1]", "s[Yes: 1, No: a]").is_err());
    // The rewrite must be defined where the original is.
    assert!(check("a", "a / a").is_err());
    // An expression that is never defined proves nothing.
    assert!(matches!(
        check("1 / 0", "1"),
        Err(CheckError::NeverDefined(_))
    ));
}

#[test]
fn every_rule_test_has_equal_values() {
    let failures: Vec<String> = crate::RULES
        .iter()
        .flat_map(|(name, rule)| {
            rule.tests()
                .iter()
                .filter_map(move |(from, to)| check_equivalent(from, to).err())
                .map(|e| e.to_string())
                .map(move |e| format!("{name}: {e}"))
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

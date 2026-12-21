//! Helpers for tests that check an algorithm on many random expressions.
//!
//! A test makes expressions from a fixed seed, so each run checks the same
//! expressions. It evaluates an expression at sample points. A sample point
//! gives a value to each variable. A variable that selects the entry of an
//! embedding gets a variant of the enumeration type of the embedding.

use crate::ast::Node;
use crate::{EnumTy, Ty, TyValue};
use num::{BigInt, BigRational};
use std::collections::BTreeMap;

/// A pseudo-random number generator with a fixed seed. It is a linear
/// congruential generator.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    /// Returns the next number in the range `0..n`.
    pub(crate) fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        // The high bits of the state are more random than the low bits.
        ((self.0 >> 33) % n as u64) as usize
    }

    /// Returns a random item of the slice.
    pub(crate) fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

/// The values that a variable takes at the sample points, as numerator and
/// denominator. The values include zero, negative values and fractions,
/// because many algorithms fail only for these values.
const SAMPLES: &[(i64, i64)] = &[
    (-3, 1),
    (-1, 1),
    (-1, 2),
    (0, 1),
    (1, 3),
    (1, 1),
    (2, 1),
    (5, 2),
];

/// The maximum number of sample points for one set of variables.
const MAX_POINTS: usize = 300;

/// Returns the names of the variables in the expressions, in order. A
/// variable that selects the entry of an embedding has the enumeration type
/// of the embedding.
pub(crate) fn variables<'a>(
    nodes: impl IntoIterator<Item = &'a Node>,
) -> Vec<(String, Option<EnumTy>)> {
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

/// Returns the sample points for the variables. With few variables, the
/// result has each combination of the sample values. Otherwise it has a
/// spread of the combinations.
pub(crate) fn points(names: &[(String, Option<EnumTy>)]) -> Vec<Vec<(String, TyValue)>> {
    let base = SAMPLES.len();
    let total = u32::try_from(names.len())
        .ok()
        .and_then(|count| base.checked_pow(count))
        .unwrap_or(usize::MAX);
    let indices: Vec<usize> = if total <= MAX_POINTS {
        (0..total).collect()
    } else {
        // The multiplier is a prime, so the indices are well mixed.
        (0..MAX_POINTS)
            .map(|k| k.wrapping_mul(2_654_435_761) % total)
            .collect()
    };
    indices
        .into_iter()
        .map(|index| {
            names
                .iter()
                .scan(index, |rest, (name, ty)| {
                    let choice = *rest % base;
                    *rest /= base;
                    let value = match ty {
                        Some(ty) => ty
                            .variant_at(choice % ty.len())
                            .expect("the position is less than the number of variants")
                            .into(),
                        None => {
                            let (numer, denom) = SAMPLES[choice];
                            BigRational::new(BigInt::from(numer), BigInt::from(denom)).into()
                        }
                    };
                    Some((name.clone(), value))
                })
                .collect()
        })
        .collect()
}

/// Returns the set of values of the expression at the sample point, with no
/// duplicates, or `None` if the expression has no value at the point.
pub(crate) fn values(n: &Node, point: &Vec<(String, TyValue)>) -> Option<Vec<TyValue>> {
    let all = n.eval(point).ok()?.collect::<Result<Vec<_>, _>>().ok()?;
    Some(all.into_iter().fold(Vec::new(), |mut set, v| {
        if !set.contains(&v) {
            set.push(v);
        }
        set
    }))
}

/// Returns a description of the first sample point where `to` does not have
/// the values of `from`, or `None` if there is no such point. The check
/// skips the points where `from` has no value: `to` can have a value there.
/// The expressions must have exact values, so they must not contain a root
/// that is not exact.
pub(crate) fn difference(from: &Node, to: &Node) -> Option<String> {
    let names = variables([from, to]);
    points(&names).into_iter().find_map(|point| {
        let expected = values(from, &point)?;
        let got = values(to, &point);
        let same = got.as_ref().is_some_and(|got| {
            got.len() == expected.len() && expected.iter().all(|v| got.contains(v))
        });
        (!same).then(|| {
            let point: Vec<String> = point.iter().map(|(n, v)| format!("{n} = {v}")).collect();
            format!(
                "`{from}` and `{to}` differ at [{}]: {expected:?} and {got:?}",
                point.join(", ")
            )
        })
    })
}

/// The operators that a random expression can have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Operators {
    /// Each operator with an exact value: no roots.
    Exact,
    /// Each operator, with roots.
    All,
    /// Mostly sums and products, so that like terms and common factors are
    /// frequent.
    Polynomial,
}

/// Returns the text of a random numeric expression. The leaves use few
/// variables and constants, so that equal operands are frequent.
pub(crate) fn expression(rng: &mut Rng, depth: u32, operators: Operators) -> String {
    if depth == 0 || rng.below(4) == 0 {
        return rng
            .pick(&["x", "y", "x", "y", "z", "0", "1", "2", "3", "2x", "0.5"])
            .to_string();
    }
    let mut operand = || expression(rng, depth - 1, operators);
    let (a, b) = (operand(), operand());
    let choice = match (rng.below(13), operators) {
        // Replace a root with a sum.
        (7 | 8, Operators::Exact | Operators::Polynomial) => 0,
        // Replace most other operators with a sum or a product.
        (choice @ (5 | 9..), Operators::Polynomial) if rng.below(3) != 0 => choice % 4,
        (choice, _) => choice,
    };
    match choice {
        0 => format!("({a} + {b})"),
        1 => format!("({a} - {b})"),
        2 => format!("({a} * {b})"),
        3 => format!("({a} / {b})"),
        4 => format!("-({a})"),
        5 => format!("|{a}|"),
        6 => {
            let exponent = rng.pick(&["-2", "-1", "0", "1", "2", "3"]);
            format!("pow({a}, {exponent})")
        }
        7 => format!("root({a}, {})", rng.pick(&["2", "4", "-2"])),
        8 => format!("root({a}, {})", rng.pick(&["3", "1", "-3"])),
        9 => format!("{}({a}, {b})", rng.pick(&["min", "max"])),
        10 => format!("({a} ± {b})"),
        11 => format!("pow({a}, {b})"),
        _ => {
            let condition = comparison(rng, depth - 1, operators);
            format!("{{{a} if {condition}; otherwise {b}}}")
        }
    }
}

/// Returns the text of a random comparison of two numeric expressions.
pub(crate) fn comparison(rng: &mut Rng, depth: u32, operators: Operators) -> String {
    let (a, b) = (
        expression(rng, depth, operators),
        expression(rng, depth, operators),
    );
    let op = rng.pick(&["==", "<", "<=", ">", ">="]);
    format!("{a} {op} {b}")
}

/// Returns `count` random expressions from the seed.
pub(crate) fn expressions(seed: u64, count: usize, depth: u32, operators: Operators) -> Vec<Node> {
    let mut rng = Rng(seed);
    (0..count)
        .map(|_| {
            let text = expression(&mut rng, depth, operators);
            Node::try_from(text.as_str()).unwrap_or_else(|e| panic!("`{text}` does not parse: {e}"))
        })
        .collect()
}

//! Benchmarks of the collection of like terms in expressions with
//! constants that come from floats.
//!
//! Run the benchmarks with `cargo bench -p minicas-core`. To measure the
//! effect of a change, save a baseline before the change and compare with
//! it after the change:
//!
//! ```text
//! cargo bench -p minicas-core -- --save-baseline before
//! cargo bench -p minicas-core -- --baseline before
//! ```

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use minicas_core::TyValue;
use minicas_core::ast::{Binary, Coefficients, Node, collect_like_terms_with};
use num::BigRational;
use std::hint::black_box;

/// The number of terms of each sum.
const TERMS: usize = 24;

/// Returns a constant node with the exact value of the float.
fn float(value: f64) -> Node {
    Node::constant(TyValue::Rational(
        BigRational::from_float(value).expect("the value is finite"),
    ))
}

/// Returns a float that differs for each index and that uses all bits of
/// the significand.
fn value(index: usize) -> f64 {
    (index as f64 + 1.0).sqrt() * 0.737
}

/// Returns the sum of the terms.
fn sum(terms: impl Iterator<Item = Node>) -> Node {
    terms
        .reduce(|acc, term| acc + term)
        .expect("the sum has a term")
}

/// Returns a variable. The sum has a third as many variables as terms, so
/// like terms combine.
fn var(index: usize) -> Node {
    Node::var(format!("x{}", index % (TERMS / 3)))
}

/// A sum of terms with one float coefficient each.
fn one_constant() -> Node {
    sum((0..TERMS).map(|i| float(value(i)) * var(i)))
}

/// A sum of terms with a float coefficient and a float divisor each.
fn quotient() -> Node {
    sum((0..TERMS).map(|i| {
        Binary::div(
            float(value(i)) * var(i) * var(i + 1),
            float(value(i + TERMS)),
        )
        .into()
    }))
}

/// A sum of terms with three float factors each.
fn three_constants() -> Node {
    sum((0..TERMS).map(|i| {
        float(value(i))
            * var(i)
            * float(value(i + TERMS))
            * var(i + 1)
            * float(value(i + 2 * TERMS))
    }))
}

/// A sum of terms with decimal coefficients. The denominators are not
/// powers of two.
fn decimal() -> Node {
    sum((0..TERMS).map(|i| {
        let coefficient = BigRational::new((1000 + 37 * i as i64).into(), 1000.into());
        let divisor = BigRational::new((7 + i as i64).into(), 3.into());
        Binary::div(
            Node::constant(TyValue::Rational(coefficient)) * var(i),
            Node::constant(TyValue::Rational(divisor)),
        )
        .into()
    }))
}

fn collect(c: &mut Criterion) {
    let cases = [
        ("one_constant", one_constant()),
        ("quotient", quotient()),
        ("three_constants", three_constants()),
        ("decimal", decimal()),
    ];
    let mut group = c.benchmark_group("collect_like_terms");
    for (name, expr) in &cases {
        for (form, coefficients) in [
            ("split", Coefficients::Split),
            ("whole", Coefficients::Whole),
        ] {
            group.bench_function(format!("{name}/{form}"), |b| {
                b.iter_batched(
                    || expr.clone(),
                    |mut n| {
                        black_box(collect_like_terms_with(&mut n, coefficients));
                        n
                    },
                    BatchSize::SmallInput,
                )
            });
        }
    }
    group.finish();
}

criterion_group!(benches, collect);
criterion_main!(benches);

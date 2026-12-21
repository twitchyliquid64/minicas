//! Measures the cost of one sample for an embedding and for the piecewise
//! function with the same values, for tables of different sizes.
//!
//! An embedding selects its entry with one indexed lookup, so its cost for
//! one sample does not depend on the number of variants. A piecewise
//! function evaluates its conditions in order.
//!
//! Run with `cargo run --release -p minicas-stats --example embed_cost`.

use minicas_core::EnumTy;
use minicas_core::ast::Node;
use minicas_stats::{Batch, BatchTrace, FitOptions, Program, fit_constants};
use std::time::Instant;

/// The number of samples in the batch.
const SAMPLES: usize = 20_000;

/// The number of passes over the batch for one measurement.
const PASSES: usize = 20;

/// Returns the position of the variant of each sample. The positions are
/// spread over the variants.
fn positions(variants: usize) -> Vec<usize> {
    (0..SAMPLES).map(|i| (i * 7919) % variants).collect()
}

/// Returns the time in nanoseconds of one forward and one backward
/// evaluation of one sample.
fn time_per_sample(n: &Node, batch: &Batch) -> f64 {
    let program = Program::new(n);
    let constants: Vec<f64> = program
        .constants(n)
        .expect("the program is the program of the expression");
    let mut evaluator = program.evaluator::<f64>(batch);
    let constant = program.constant_ids()[0];
    let start = Instant::now();
    let sum: f64 = (0..PASSES)
        .flat_map(|_| 0..SAMPLES)
        .filter_map(|row| {
            let backward = evaluator.forward(row, &constants)?.backward();
            Some(backward.residual()? + backward.sensitivity(constant).unwrap_or(0.0))
        })
        .sum();
    let nanoseconds = start.elapsed().as_secs_f64() * 1e9 / (PASSES * SAMPLES) as f64;
    // Use the sum, so that the compiler keeps the evaluation.
    assert!(sum.is_finite());
    nanoseconds
}

fn main() {
    println!("variants  embedding ns/sample  piecewise ns/sample  fit of the embedding ms");
    for variants in [3, 30, 300] {
        let ty = EnumTy::new((0..variants).map(|i| format!("V{i}")))
            .expect("the names are different identifiers");
        let positions = positions(variants);
        let xs: Vec<f64> = (0..SAMPLES).map(|i| 1.0 + (i % 17) as f64).collect();
        let targets: Vec<f64> = positions
            .iter()
            .zip(&xs)
            .map(|(position, x)| (*position as f64 + 1.0) * x)
            .collect();

        // The embedding `s[V0: 1, V1: 1, ...] * x`.
        let table: Vec<String> = ty.names().map(|name| format!("{name}: 1")).collect();
        let embedding: Node = format!("s[{}] * x", table.join(", "))
            .parse()
            .expect("the text is an expression");
        let embedding_batch = Batch::new([("x", xs.clone())])
            .and_then(|batch| {
                batch.with_categories(
                    "s",
                    ty.clone(),
                    positions.iter().map(|position| {
                        ty.variant_at(*position)
                            .expect("the position is less than the number of variants")
                    }),
                )
            })
            .and_then(|batch| batch.with_targets(targets.clone()))
            .expect("the columns have one value for each sample");

        // The piecewise function with the same values. The rational
        // variable `p` holds the position of the variant.
        let branches: Vec<String> = (0..variants - 1)
            .map(|i| format!("1 if p == {i}; "))
            .collect();
        let piecewise: Node = format!("{{{}otherwise 1}} * x", branches.concat())
            .parse()
            .expect("the text is an expression");
        let piecewise_batch = Batch::new([
            ("x", xs),
            ("p", positions.iter().map(|p| *p as f64).collect()),
        ])
        .and_then(|batch| batch.with_targets(targets))
        .expect("the columns have one value for each sample");

        let start = Instant::now();
        let report = fit_constants(
            &BatchTrace::collect(&embedding, &embedding_batch),
            &FitOptions::default(),
        )
        .expect("the batch has targets and the expression has constants");
        let fit_ms = start.elapsed().as_secs_f64() * 1e3;
        assert!(report.final_loss < 1e-12);

        println!(
            "{variants:>8}  {:>19.1}  {:>19.1}  {fit_ms:>23.1}",
            time_per_sample(&embedding, &embedding_batch),
            time_per_sample(&piecewise, &piecewise_batch),
        );
    }
}

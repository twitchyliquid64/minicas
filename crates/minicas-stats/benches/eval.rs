//! Benchmarks of the float evaluation of a batch: the collection of a
//! [BatchTrace] and of an [ExprStats], the search for a dependence, the
//! fit of the constants, the search for thresholds, the proposals of
//! [prune] and the backward pass of a
//! [BlockEvaluator](minicas_stats::BlockEvaluator).
//!
//! Run all benchmarks with `cargo bench -p minicas-stats`. Give a filter to
//! run a part of them, for example `cargo bench -p minicas-stats -- trace`.
//!
//! To measure the effect of a change, save a baseline before the change
//! and compare with it after the change:
//!
//! ```text
//! cargo bench -p minicas-stats -- --save-baseline before
//! cargo bench -p minicas-stats -- --baseline before
//! ```
//!
//! The second command prints the change of the time of each benchmark.

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use minicas_core::EnumTy;
use minicas_core::ast::Node;
use minicas_stats::{
    Batch, BatchTrace, ConstantForm, DependenceOptions, ExprStats, FitOptions, Loss, Pass, Program,
    PruneOptions, dependences, fit_constants, fittable_constants, prune, tune_thresholds,
};
use std::hint::black_box;

/// The number of samples of each batch. It is not a multiple of a power
/// of two, so an evaluation in blocks has a last block that is not full.
const SAMPLES: usize = 10_000;

/// The number of variants of the enumeration type of the embedding.
const VARIANTS: usize = 30;

/// One expression and the batch that it is evaluated for.
struct Case {
    name: &'static str,
    expr: Node,
    batch: Batch,
}

/// Returns `count` numbers in the range from `low` to `high`. The sequence
/// is the same for each run, so two runs measure the same work.
fn uniform(seed: u64, count: usize, low: f64, high: f64) -> Vec<f64> {
    (0..count)
        .scan(seed, |state, _| {
            // The constants of the linear congruential generator of Knuth.
            *state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            // The top 53 bits give a number in the range from 0 to 1.
            Some(low + (high - low) * ((*state >> 11) as f64 / (1u64 << 53) as f64))
        })
        .collect()
}

/// Returns the enumeration type of the embedding and the position of the
/// variant of each sample.
fn variants() -> (EnumTy, Vec<usize>) {
    let ty = EnumTy::new((0..VARIANTS).map(|i| format!("V{i}")))
        .expect("the names are different identifiers");
    (ty, (0..SAMPLES).map(|i| (i * 7919) % VARIANTS).collect())
}

/// Returns the batch with the real columns `x`, `y`, `z` and `g`, the
/// column of variants `s`, and the targets. `g` holds integers, and some
/// of them are zero. The target of a sample is `target(x, y, z)`.
fn batch(target: impl Fn(f64, f64, f64) -> f64) -> Batch {
    let x = uniform(1, SAMPLES, -2.0, 2.0);
    let y = uniform(2, SAMPLES, 0.5, 4.0);
    let z = uniform(3, SAMPLES, -1.0, 1.0);
    let g: Vec<f64> = uniform(4, SAMPLES, -8.0, 8.0)
        .into_iter()
        .map(f64::round)
        .collect();
    let targets = x
        .iter()
        .zip(&y)
        .zip(&z)
        .map(|((x, y), z)| target(*x, *y, *z))
        .collect();
    let (ty, positions) = variants();
    Batch::new([("x", x), ("y", y), ("z", z), ("g", g)])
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
        .and_then(|batch| batch.with_targets(targets))
        .expect("the columns have one value for each sample")
}

/// Returns the cases. The constants of each expression are not the
/// constants of its targets, so a fit has work to do.
fn cases() -> Vec<Case> {
    let case = |name, expr: &str, batch| Case {
        name,
        expr: expr.parse().expect("the text is an expression"),
        batch,
    };
    let table: Vec<String> = (0..VARIANTS).map(|i| format!("V{i}: 1")).collect();
    vec![
        case(
            "polynomial",
            "3 * pow(x, 2) + 2 * x * y - 0.5 * y + 1",
            batch(|x, y, _| 2.0 * x * x + 3.0 * x * y - y + 0.5),
        ),
        // The exponents and the index of the root are constants that a
        // fit does not change.
        case(
            "powers",
            "1.5 * pow(x, 3) + 0.7 * pow(y, 2) * x - 2 * root(y, 2) + 0.3 * pow(z, 4)",
            batch(|x, y, z| x * x * x + y * y * x - y.sqrt() + 0.5 * z.powi(4)),
        ),
        case(
            "rational",
            "(2 * x + 1) / (pow(y, 2) + 3) + 0.25 * z",
            batch(|x, y, z| (x + 2.0) / (y * y + 1.0) + 0.5 * z),
        ),
        case(
            "piecewise",
            "{2 * x + 1 if x < 0.5; 3 * y - x if y > 2; otherwise x * y}",
            batch(|x, y, _| {
                if x < 0.0 {
                    x + 2.0
                } else if y > 2.5 {
                    2.0 * y - x
                } else {
                    x * y
                }
            }),
        ),
        // The division has an error for the samples that do not select
        // its branch.
        case(
            "guarded_division",
            "{2 * y / g if |g| > 0; otherwise 1} + 0.5 * x",
            batch(|x, y, _| y + x),
        ),
        case(
            "embedding",
            &format!("s[{}] * x + 0.5", table.join(", ")),
            batch(|x, _, _| 3.0 * x + 1.0),
        ),
    ]
}

/// Measures [BatchTrace::collect] and [BatchTrace::collect_as] with `f32`
/// floats: one forward and one backward evaluation of each sample.
fn trace(c: &mut Criterion) {
    let mut group = c.benchmark_group("trace");
    group.throughput(Throughput::Elements(SAMPLES as u64));
    for case in cases() {
        group.bench_with_input(BenchmarkId::new("f64", case.name), &case, |b, case| {
            b.iter(|| BatchTrace::collect(black_box(&case.expr), &case.batch).residual_count());
        });
        group.bench_with_input(BenchmarkId::new("f32", case.name), &case, |b, case| {
            b.iter(|| {
                BatchTrace::<f32>::collect_as(black_box(&case.expr), &case.batch).residual_count()
            });
        });
    }
    group.finish();
}

/// Measures [ExprStats::collect]: one forward and one backward evaluation
/// of each sample, and the statistics of each node.
fn stats(c: &mut Criterion) {
    let mut group = c.benchmark_group("stats");
    group.throughput(Throughput::Elements(SAMPLES as u64));
    for case in cases() {
        group.bench_function(case.name, |b| {
            b.iter(|| {
                ExprStats::collect(black_box(&case.expr), &case.batch, Loss::SquaredError)
                    .residual_count()
            });
        });
    }
    group.finish();
}

/// Measures [prune] with the statistics of each case. The statistics are
/// collected before the measurement.
fn pruning(c: &mut Criterion) {
    let mut group = c.benchmark_group("prune");
    let options = PruneOptions {
        constants: ConstantForm::SimplestFraction {
            max_denominator: 1000,
        },
    };
    for case in cases() {
        let stats = ExprStats::collect(&case.expr, &case.batch, Loss::SquaredError);
        group.bench_function(case.name, |b| {
            b.iter(|| {
                prune(black_box(&case.expr), &stats, &options)
                    .expect("the statistics come from the expression")
                    .len()
            });
        });
    }
    group.finish();
}

/// Measures [dependences] with the default options: one backward
/// evaluation of 1024 samples, and the sums for each pair of a
/// subexpression and a column of the batch.
fn dependence(c: &mut Criterion) {
    let mut group = c.benchmark_group("dependences");
    let options = DependenceOptions::default();
    for case in cases() {
        group.bench_function(case.name, |b| {
            b.iter(|| {
                dependences(black_box(&case.expr), &case.batch, &options)
                    .expect("the batch has targets")
                    .len()
            });
        });
    }
    group.finish();
}

/// Measures [fit_constants] with a trace that exists: some forward and
/// backward evaluations of the batch with different constants.
fn fit(c: &mut Criterion) {
    let mut group = c.benchmark_group("fit");
    for case in cases() {
        let trace = BatchTrace::collect(&case.expr, &case.batch);
        group.bench_function(case.name, |b| {
            b.iter(|| {
                fit_constants(black_box(&trace), &FitOptions::default()).map(|r| r.final_loss)
            });
        });
    }
    group.finish();
}

/// Measures [tune_thresholds] with a trace that exists: many forward
/// evaluations of the batch, each with one different constant.
fn thresholds(c: &mut Criterion) {
    let mut group = c.benchmark_group("thresholds");
    for case in cases()
        .into_iter()
        .filter(|case| matches!(case.name, "piecewise" | "guarded_division"))
    {
        let trace = BatchTrace::collect(&case.expr, &case.batch);
        group.bench_function(case.name, |b| {
            b.iter(|| tune_thresholds(black_box(&trace), Loss::SquaredError).map(|p| p.len()));
        });
    }
    group.finish();
}

/// Returns the position in the constants of the program of each constant
/// that [fittable_constants] returns.
fn fittable_positions(program: &Program, expr: &Node) -> Vec<usize> {
    let fittable = fittable_constants(expr);
    program
        .constant_ids()
        .iter()
        .enumerate()
        .filter(|(_, id)| fittable.contains(id))
        .map(|(position, _)| position)
        .collect()
}

/// Measures one backward pass of a [BlockEvaluator](minicas_stats::BlockEvaluator)
/// over the batch, and the sum of the derivative of the root with respect
/// to each fittable constant.
///
/// `rows` reads the list of derivatives of each sample and selects the
/// fittable constants. `columns` computes derivatives for the fittable
/// constants only, and reads one column of derivatives for each of them.
fn backward(c: &mut Criterion) {
    let mut group = c.benchmark_group("backward");
    group.throughput(Throughput::Elements(SAMPLES as u64));
    for case in cases() {
        let program = Program::new(&case.expr);
        let constants: Vec<f64> = program
            .constants(&case.expr)
            .expect("the program is the program of the expression");
        let positions = fittable_positions(&program, &case.expr);
        let is_fittable: Vec<bool> = (0..constants.len())
            .map(|position| positions.contains(&position))
            .collect();

        let mut evaluator = program.block_evaluator::<f64>(&case.batch);
        let mut derivatives = Vec::new();
        group.bench_function(BenchmarkId::new("rows", case.name), |b| {
            b.iter(|| {
                let mut sums = vec![0.0; constants.len()];
                evaluator
                    .run(black_box(&constants), Pass::Backward, |block| {
                        for row in 0..block.len() {
                            derivatives.clear();
                            block.derivatives(row, &mut derivatives);
                            for (position, derivative) in &derivatives {
                                if is_fittable[*position] {
                                    sums[*position] += derivative;
                                }
                            }
                        }
                    })
                    .expect("the number of constants is correct");
                sums
            });
        });

        let mut evaluator = program
            .block_evaluator::<f64>(&case.batch)
            .with_derivatives_for(positions.iter().copied());
        let mut column = Vec::new();
        group.bench_function(BenchmarkId::new("columns", case.name), |b| {
            b.iter(|| {
                let mut sums = vec![0.0; constants.len()];
                evaluator
                    .run(black_box(&constants), Pass::Backward, |block| {
                        for position in &positions {
                            block.derivative_column(*position, &mut column);
                            sums[*position] += column.iter().sum::<f64>();
                        }
                    })
                    .expect("the number of constants is correct");
                sums
            });
        });
    }
    group.finish();
}

criterion_group!(
    benches, trace, stats, pruning, dependence, fit, thresholds, backward
);
criterion_main!(benches);

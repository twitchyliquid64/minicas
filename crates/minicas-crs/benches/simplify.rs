//! Benchmarks of [simplify_with] on expressions of 30 to 60 nodes. A search
//! for an expression that fits data simplifies many expressions of this
//! size.
//!
//! Run the benchmarks with `cargo bench -p minicas-crs`. To measure the
//! effect of a change, save a baseline before the change and compare with
//! it after the change:
//!
//! ```text
//! cargo bench -p minicas-crs -- --save-baseline before
//! cargo bench -p minicas-crs -- --baseline before
//! ```

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use minicas_core::ast::Node;
use minicas_crs::{Cancellation, RuleSet, SimplifyOptions, simplify_with};
use std::hint::black_box;

/// The expressions, each with a name. The names say which step of a pass
/// has the most work.
const CASES: [(&str, &str); 9] = [
    // No rule matches, and the passes do not change the expression.
    (
        "fixed_point",
        "0.37 * pow(x0, 2) * x1 + 1.52 * x2 / (x3 + 0.81) + min(x0 * x4, 2.6 * x1 - x2) \
         + 0.44 * |x3 - 1.9 * x4| - 3.07 * root(x1 + 4.2, 2) * x0 + max(x2, 0.15 * x3) / (x4 + 7.3)",
    ),
    // The rules remove terms and factors.
    (
        "identities",
        "(x0 + 0) * 1 + (x1 - x1) * x2 + pow(x3, 1) * pow(x3, 2) + --x4 / 1 \
         + min(x0, x0) + 0 * (x1 + x2) + (x2 * 3) * 2 + max(x3, x4) - max(x4, x3) \
         + x0 / x0 + |-(x1 * x4)|",
    ),
    // The like terms of the sum combine.
    (
        "like_terms",
        "0.5 * x0 + 1.25 * x1 * x2 - 0.75 * x0 + x2 * x1 * 2.5 + 3 * pow(x3, 2) \
         - x3 * x3 + x4 / 4 + 0.3 * x4 + 1.1 - x0 * 0.2 + 2.2 + x1 * x2 / 8",
    ),
    // The operands of `min` and `max` are large.
    (
        "min_max",
        "min(max(x0 + 1.5 * x1, x2 * x3 - 0.4), max(x2 * x3 - 0.4, x0 + 1.5 * x1)) \
         + max(min(x4, 2.5), min(0.7 * x0 * x1, x3 / (x2 + 1.3))) \
         * min(x1 - x4, max(x0, pow(x2, 2)) + 0.9)",
    ),
    // The expression has a piecewise function and comparisons.
    (
        "piecewise",
        "{0.8 * x0 + x1 * x2 if x3 < 1.5; pow(x1, 2) - 0.3 * x4 if x3 < 4.25; otherwise x2 / (x0 + 2.1)} \
         * (x4 + 0.6) + {x1 if x0 >= x2; otherwise x1} - 1.7 * min(x3, x4 * x0)",
    ),
    // The expression has embeddings with different selectors. No
    // embedding changes.
    (
        "embeddings_fixed_point",
        "0.37 * e1[H: x0, C: 1.5, O: x1, N: 2.5] * x2 + e2[A: x3 + 1, B: x4] \
         - 1.2 * e1[H: 2, C: x2, O: 3.5, N: x0] / e2[A: x1, B: x3 + 0.5] \
         + pow(e1[H: x4, C: 1, O: 2, N: x3], 2) + min(e2[A: 1, B: 2], x0)",
    ),
    // The embeddings have constant entries, as after a fit. No embedding
    // changes.
    (
        "embedding_tables",
        "0.37 * x0 + e1[H: 1.5, C: 2.5, O: 3, N: 4] + x1 * e2[A: 1, B: 2] \
         + x2 * e1[H: 0.1, C: 0.2, O: 0.3, N: 0.4] + pow(x3, 2) * e3[P: 7, Q: 8, R: 9] \
         - x4 / e2[A: 3, B: 5]",
    ),
    // The embeddings combine with the constants and with each other, and
    // the common subexpressions of their entries move out.
    (
        "embeddings",
        "698.1 * x0 - 224700 + 0.9998 * e1[H: 224700, C: 224600, O: 224600, N: 224700] \
         + x1 * e1[H: x2 + 1, C: x2 + 3, O: x2, N: x2 + 2] \
         + e1[H: 2 * x3, C: 3 * x3, O: x3, N: 4 * x3] * e1[H: x4, C: 1, O: 2, N: x4] \
         + pow(e1[H: x0, C: 2, O: 3, N: 4], e1[H: 2, C: 2, O: 3, N: 2]) - e2[A: 1, B: 2]",
    ),
    // The terms with a constant embedding as a coefficient combine. An
    // embedding in an entry of an embedding with the same selector becomes
    // its selected entry. An operation on a constant embedding and a
    // constant becomes one embedding.
    (
        "embedding_operations",
        "e1[H: 1.5, C: 2.5, O: 3, N: 4] * x0 + 2.2 * x0 + x0 * e1[H: 0.1, C: 0.2, O: 0.3, N: 0.4] \
         + e1[H: x1, C: e1[H: 1, C: x2, O: 3, N: 4], O: x3 * e1[H: 1, C: 2, O: x4, N: 4], N: 2] \
         + pow(e2[A: 3, B: 5], 2) * x1 + max(e2[A: 1, B: 2], 1.5) \
         + |e3[P: -7, Q: 8, R: -9]| * x2 + e2[A: x3 * x4, B: -(x3 * x4)]",
    ),
];

/// Returns the expression of each case.
fn cases() -> Vec<(&'static str, Node)> {
    CASES
        .iter()
        .map(|(name, source)| {
            let n: Node = source.parse().expect("the expression of the case parses");
            (*name, n)
        })
        .collect()
}

fn simplify(c: &mut Criterion) {
    let options = [
        ("default", SimplifyOptions::new(RuleSet::Default)),
        (
            "default_skip_cancellation",
            SimplifyOptions::new(RuleSet::Default).cancellation(Cancellation::Skip),
        ),
        ("all", SimplifyOptions::new(RuleSet::All)),
    ];
    let mut group = c.benchmark_group("simplify_with");
    for (name, expr) in &cases() {
        for (set, options) in &options {
            group.bench_function(format!("{name}/{set}"), |b| {
                b.iter_batched(
                    || expr.clone(),
                    |mut n| {
                        black_box(simplify_with(&mut n, options.clone()))
                            .expect("the expression has a fixed point");
                        n
                    },
                    BatchSize::SmallInput,
                )
            });
        }
    }
    group.finish();
}

criterion_group!(benches, simplify);
criterion_main!(benches);

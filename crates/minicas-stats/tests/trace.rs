//! Tests of the float evaluation of a batch that the strategies share.
use minicas_core::ast::Node;
use minicas_stats::{
    Batch, BatchTrace, ExprStats, FitOptions, Gauge, Loss, RedundancyOptions, fit_constants,
    redundant_directions, resample_weights, tune_thresholds,
};

fn parse(s: &str) -> Node {
    s.parse().unwrap()
}

fn xs(values: &[f64]) -> Batch {
    Batch::new([("x", values.to_vec())]).unwrap()
}

#[test]
fn trace_without_targets_has_no_residuals() {
    let n = parse("2 * x");
    let batch = xs(&[1.0, 2.0]);
    let trace = BatchTrace::collect(&n, &batch);
    assert_eq!(trace.sample_count(), 2);
    assert_eq!(trace.residual_count(), 0);
    assert_eq!(trace.mean_loss(Loss::SquaredError), None);
}

#[test]
fn sample_with_an_error_has_no_residual() {
    let n = parse("1 / x");
    let batch = xs(&[0.0, 2.0]).with_targets(vec![1.0, 1.0]).unwrap();
    let trace = BatchTrace::collect(&n, &batch);
    assert_eq!(trace.residuals().collect::<Vec<_>>(), vec![None, Some(0.5)]);
}

#[test]
fn mean_loss_agrees_with_the_exact_statistics() {
    let n = parse("{3 * x if x < 1; otherwise x + 2}");
    let batch = xs(&[-1.0, 0.5, 1.0, 4.0])
        .with_targets(vec![0.0, 1.0, 2.0, 8.0])
        .unwrap();
    let trace = BatchTrace::collect(&n, &batch);
    let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
    assert_eq!(trace.mean_loss(Loss::SquaredError), stats.mean_loss());
    assert_eq!(trace.residual_count() as u64, stats.residual_count());
}

#[test]
fn directions_of_the_trace_are_the_directions_of_the_fit() {
    // The constants have the smallest norm, so the fit does not move them
    // and it reports the directions at the constants of the expression.
    let n = parse("2 * (2 * x)");
    let batch = xs(&[1.0, 2.0, 3.0])
        .with_targets(vec![4.0, 8.0, 12.0])
        .unwrap();
    let options = FitOptions {
        gauge: Gauge::MinimumNorm,
        ..FitOptions::default()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
    assert_eq!(report.expr, n);
    let trace = BatchTrace::collect(&n, &batch);
    assert_eq!(
        redundant_directions(&trace, &RedundancyOptions::default()),
        Ok(report.redundant)
    );
}

#[test]
fn single_precision_trace_serves_each_function() {
    let n = parse("{2 * x + 0 if x < 0; otherwise 10}");
    let batch = xs(&[-2.0, -1.0, 1.0, 2.0])
        .with_targets(vec![-6.0, -3.0, -3.0, 10.0])
        .unwrap();
    let trace = BatchTrace::<f32>::collect_as(&n, &batch);
    assert_eq!(trace.residuals().nth(2), Some(Some(-13.0f32)));
    assert_eq!(resample_weights(&trace, 0.0), vec![0.5, 0.25, 3.25, 0.0]);
    assert_eq!(
        redundant_directions(&trace, &RedundancyOptions::default()),
        Ok(vec![])
    );
    let tuned = tune_thresholds(&trace, Loss::SquaredError).unwrap();
    assert_eq!(
        tuned[0].apply(&n),
        Some(parse("{2 * x + 0 if x < 1.5; otherwise 10}"))
    );
    let report = fit_constants(&trace, &FitOptions::default()).unwrap();
    assert!(report.final_loss < report.initial_loss);
}

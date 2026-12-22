//! Tests of the uncertainty of the fitted constants and of the
//! replacement of a constant with a simple number.

use minicas_core::TyValue;
use minicas_core::ast::{Node, NodeId, NodeIndex};
use minicas_stats::{
    Batch, BatchTrace, ConstantSignificance, FitError, FitOptions, Loss, Parameter, Parameters,
    SnapLimit, SnapOptions, constant_significance, fit_constants, snap_constants,
};

fn parse(text: &str) -> Node {
    text.parse().unwrap()
}

/// Returns `count` numbers in the range from `low` to `high`. Two
/// different seeds give two sequences with no relation.
fn column(seed: u64, count: usize, low: f64, high: f64) -> Vec<f64> {
    // The constants of the linear congruential generator of Knuth.
    let step = |state: &u64| {
        Some(
            state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407),
        )
    };
    std::iter::successors(step(&seed), step)
        .take(count)
        .map(|state| low + (high - low) * (state >> 40) as f64 / (1u64 << 24) as f64)
        .collect()
}

/// Returns a batch with the columns `x` and `y`. The target of a sample
/// is the value of the function plus an error with the given size.
fn batch(count: usize, noise: f64, target: impl Fn(f64, f64) -> f64) -> Batch {
    let (x, y) = (column(1, count, -2.0, 2.0), column(2, count, 0.5, 4.0));
    let targets = x
        .iter()
        .zip(&y)
        .zip(column(3, count, -noise, noise))
        .map(|((x, y), error)| target(*x, *y) + error)
        .collect();
    Batch::new([("x", x), ("y", y)])
        .unwrap()
        .with_targets(targets)
        .unwrap()
}

fn id(n: &Node, path: &[usize]) -> NodeId {
    NodeIndex::new(n).id_at(path.iter().copied()).unwrap()
}

fn fitted(n: &Node, batch: &Batch, parameters: Parameters) -> (Node, f64) {
    let options = FitOptions {
        parameters,
        ..FitOptions::default()
    };
    let report = fit_constants(&BatchTrace::collect(n, batch), &options).unwrap();
    (report.expr, report.final_loss)
}

fn significance(n: &Node, batch: &Batch) -> Vec<ConstantSignificance> {
    constant_significance(&BatchTrace::collect(n, batch), &Parameters::Constants).unwrap()
}

fn rational(text: &str) -> TyValue {
    let ctx: [(&str, TyValue); 0] = [];
    parse(text).finite_eval(&ctx).unwrap()
}

#[test]
fn the_predicted_increase_is_exact_for_a_linear_expression() {
    let batch = batch(200, 0.3, |x, y| 2.0 * x + 0.5 * y + 1.0);
    let (n, smallest) = fitted(&parse("1 * x + 1 * y + 0"), &batch, Parameters::Constants);
    let found = significance(&n, &batch);
    let slope = found[0];
    assert!((slope.estimate - slope.value).abs() < 1e-9);
    // Set the slope to 1.5 and fit the two other constants.
    let mut changed = n.clone();
    *changed.get_mut([0, 0, 0]).unwrap() = Node::constant(rational("3 / 2"));
    let others = Parameters::Only(vec![
        Parameter::linear(found[1].id),
        Parameter::linear(found[2].id),
    ]);
    let (_, measured) = fitted(&changed, &batch, others);
    let predicted = slope.predicted_increase(1.5);
    assert!(
        (measured - smallest - predicted).abs() < 1e-9 * predicted,
        "{measured} {smallest} {predicted}"
    );
}

#[test]
fn the_estimate_is_the_fitted_value_before_a_fit() {
    let batch = batch(200, 0.3, |x, y| 2.0 * x + 0.5 * y + 1.0);
    let start = parse("1 * x + 1 * y + 0");
    let (n, _) = fitted(&start, &batch, Parameters::Constants);
    significance(&start, &batch)
        .iter()
        .zip(significance(&n, &batch))
        .for_each(|(before, after)| {
            assert!((before.estimate - after.value).abs() < 1e-9);
        });
}

#[test]
fn a_needed_constant_is_far_from_zero_and_a_spare_constant_is_not() {
    // The targets have no offset and no term with `y`.
    let batch = batch(400, 0.5, |x, _| 2.0 * x);
    let (n, _) = fitted(&parse("1 * x + 1 * y + 1"), &batch, Parameters::Constants);
    let found = significance(&n, &batch);
    assert!(found[0].z_score(0.0).unwrap() > 20.0);
    assert!(found[1].z_score(0.0).unwrap() < 3.0);
    assert!(found[2].z_score(0.0).unwrap() < 3.0);
    // The true value is in the range of the standard error.
    assert!(found[0].z_score(2.0).unwrap() < 3.0);
}

#[test]
fn the_standard_error_decreases_with_more_samples() {
    let error = |count: usize| {
        let batch = batch(count, 0.5, |x, _| 2.0 * x);
        let (n, _) = fitted(&parse("1 * x + 1"), &batch, Parameters::Constants);
        significance(&n, &batch)[0].standard_error.unwrap()
    };
    let (few, many) = (error(100), error(1600));
    // 16 times the samples give a quarter of the standard error.
    assert!(many < 0.35 * few && many > 0.18 * few, "{few} {many}");
}

#[test]
fn a_constant_that_the_batch_does_not_identify_has_no_standard_error() {
    // The two factors are redundant, and no sample selects the third
    // branch.
    let n = parse("{2 * (3 * x) if x < 100; otherwise 7}");
    let found = significance(&n, &batch(100, 0.1, |x, _| 6.0 * x));
    assert_eq!(found.len(), 3);
    found.iter().for_each(|item| {
        assert_eq!(item.standard_error, None);
        assert_eq!(item.predicted_increase(0.0), 0.0);
        assert_eq!(item.z_score(0.0), None);
    });
}

#[test]
fn snap_gives_simple_numbers_to_the_constants_of_a_fit_with_noise() {
    let batch = batch(400, 0.3, |x, y| x + 2.0 * y);
    let (n, loss) = fitted(&parse("3 * x + 1 * y + 1"), &batch, Parameters::Constants);
    let report = snap_constants(&n, &batch, &SnapOptions::default()).unwrap();
    assert_eq!(report.expr, parse("1 * x + 2 * y + 0"));
    assert_eq!(report.snaps.len(), 3);
    assert!((report.initial_loss - loss).abs() < 1e-12);
    assert!(report.final_loss <= 1.01 * loss);
    let measured = BatchTrace::collect(&report.expr, &batch)
        .mean_loss(Loss::SquaredError)
        .unwrap();
    assert!((report.final_loss - measured).abs() < 1e-12);
    assert_eq!(report.snaps.last().unwrap().loss, report.final_loss);
}

#[test]
fn snap_keeps_a_constant_that_has_no_simple_value() {
    let batch = batch(400, 0.01, |x, y| 2.37 * x + y);
    let (n, _) = fitted(&parse("1 * x + 3 * y"), &batch, Parameters::Constants);
    let report = snap_constants(&n, &batch, &SnapOptions::default()).unwrap();
    let snapped: Vec<NodeId> = report.snaps.iter().map(|snap| snap.id).collect();
    assert_eq!(snapped, vec![id(&n, &[1, 0])]);
    assert_eq!(report.expr.get([1, 0]), Some(&parse("1")));
    // The fit changes the constant that keeps a value with no simple
    // fraction.
    let slope = report.expr.get([0, 0]).unwrap().as_const().unwrap();
    assert!((slope.value().to_f64().unwrap() - 2.37).abs() < 0.01);
}

#[test]
fn snap_finds_a_fraction() {
    let batch = batch(200, 0.0, |x, _| x / 3.0);
    let (n, _) = fitted(&parse("1 * x"), &batch, Parameters::Constants);
    let options = |max_denominator| SnapOptions {
        max_denominator,
        max_increase: 1e-20,
        ..SnapOptions::default()
    };
    let report = snap_constants(&n, &batch, &options(12)).unwrap();
    assert_eq!(report.snaps[0].to, rational("1 / 3"));
    assert_eq!(
        report.expr.get([0]),
        Some(&Node::constant(rational("1 / 3")))
    );
    // With integers only, the constant keeps its value.
    assert_eq!(snap_constants(&n, &batch, &options(1)).unwrap().expr, n);
}

#[test]
fn snap_with_no_allowed_increase_keeps_an_exact_fit() {
    let n = parse("2.5 * x + 0.75");
    let batch = batch(100, 0.0, |x, _| 2.5 * x + 0.75);
    let options = SnapOptions {
        limit: SnapLimit::RelativeIncrease(0.0),
        ..SnapOptions::default()
    };
    let report = snap_constants(&n, &batch, &options).unwrap();
    assert_eq!((report.expr, report.snaps), (n, vec![]));
}

#[test]
fn snap_changes_only_the_given_constants() {
    let batch = batch(400, 0.3, |x, y| x + 2.0 * y);
    let (n, _) = fitted(&parse("3 * x + 1 * y + 1"), &batch, Parameters::Constants);
    let offset = id(&n, &[1]);
    let options = SnapOptions {
        parameters: Parameters::Only(vec![Parameter::linear(offset)]),
        ..SnapOptions::default()
    };
    let report = snap_constants(&n, &batch, &options).unwrap();
    assert_eq!(report.snaps.len(), 1);
    assert_eq!(
        (report.snaps[0].id, &report.snaps[0].to),
        (offset, &rational("0"))
    );
    // The other constants keep their values: the fit does not change a
    // constant that is not a parameter.
    assert_eq!(report.expr.get([0]), n.get([0]));
}

#[test]
fn snap_restores_a_constant_if_the_measured_loss_is_too_large() {
    // The expression is not a linear function of the constant in the
    // divisor, so the prediction is not exact. The measured loss decides.
    let batch = batch(300, 0.05, |x, y| x / (y + 1.3));
    let (n, loss) = fitted(&parse("1 * x / (y + 1)"), &batch, Parameters::Constants);
    let report = snap_constants(&n, &batch, &SnapOptions::default()).unwrap();
    assert!(report.final_loss <= 1.01 * loss);
    report
        .snaps
        .iter()
        .for_each(|snap| assert!(snap.loss <= 1.01 * loss));
}

#[test]
fn invalid_input_is_an_error() {
    let n = parse("2 * x");
    let no_targets = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
    assert_eq!(
        constant_significance(
            &BatchTrace::collect(&n, &no_targets),
            &Parameters::Constants
        ),
        Err(FitError::NoTargets)
    );
    assert_eq!(
        snap_constants(&n, &no_targets, &SnapOptions::default()),
        Err(FitError::NoTargets)
    );
    let batch = batch(10, 0.0, |x, _| x);
    let not_a_constant = SnapOptions {
        parameters: Parameters::Only(vec![Parameter::linear(id(&n, &[1]))]),
        ..SnapOptions::default()
    };
    assert_eq!(
        snap_constants(&n, &batch, &not_a_constant),
        Err(FitError::NotAConstant(id(&n, &[1])))
    );
    assert_eq!(
        snap_constants(&parse("x"), &batch, &SnapOptions::default()),
        Err(FitError::NoParameters)
    );
}

#[test]
fn the_default_limit_depends_on_the_number_of_samples() {
    // The same expression and the same size of the error, for a small and
    // a large batch. The default limit gives the simple numbers to both.
    [30, 3000].into_iter().for_each(|count| {
        let batch = batch(count, 0.3, |x, y| x + 2.0 * y);
        let (n, loss) = fitted(&parse("3 * x + 1 * y + 1"), &batch, Parameters::Constants);
        let report = snap_constants(&n, &batch, &SnapOptions::default()).unwrap();
        assert_eq!(report.expr, parse("1 * x + 2 * y + 0"), "{count} samples");
        let limit = SnapLimit::default().relative_increase(count, 3);
        assert!(report.final_loss <= (1.0 + limit) * loss);
    });
    // A fixed fraction of 1 percent is too small for the small batch.
    let batch = batch(30, 0.3, |x, y| x + 2.0 * y);
    let (n, _) = fitted(&parse("3 * x + 1 * y + 1"), &batch, Parameters::Constants);
    let fixed = SnapOptions {
        limit: SnapLimit::RelativeIncrease(0.01),
        ..SnapOptions::default()
    };
    assert!(snap_constants(&n, &batch, &fixed).unwrap().snaps.len() < 3);
}

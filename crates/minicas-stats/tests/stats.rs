//! Tests of the statistics that [ExprStats::collect] records for each
//! node.
use minicas_core::ast::{Node, NodeId};
use minicas_stats::{
    Batch, Distinct, ErrorKind, ExprStats, Loss, MergeError, NodeStats, interval_range,
};

fn parse(s: &str) -> Node {
    s.parse().unwrap()
}

fn close(a: f64, b: f64) -> bool {
    (a - b).abs() <= 1e-9 * (1.0 + a.abs().max(b.abs()))
}

/// Returns a batch with the variable `x` and no targets.
fn xs(values: &[f64]) -> Batch {
    Batch::new([("x", values.to_vec())]).unwrap()
}

/// Returns a batch with the variable `x` and the targets `f(x)`.
fn xs_with(values: &[f64], f: impl Fn(f64) -> f64) -> Batch {
    let targets = values.iter().map(|x| f(*x)).collect();
    xs(values).with_targets(targets).unwrap()
}

fn collect(expr: &str, batch: &Batch) -> ExprStats {
    ExprStats::collect(&parse(expr), batch, Loss::SquaredError)
}

/// Returns the statistics of the node at the path.
fn at<'a>(stats: &'a ExprStats, path: &[usize]) -> &'a NodeStats {
    stats.node(id_at(stats, path)).unwrap()
}

fn id_at(stats: &ExprStats, path: &[usize]) -> NodeId {
    stats.index().id_at(path.iter().copied()).unwrap()
}

const XS: [f64; 6] = [-2.0, -1.0, 0.0, 1.0, 2.0, 4.0];

#[test]
fn each_node_counts_the_samples_that_reach_it() {
    let stats = collect("{x + 1 if x < 0; otherwise 2x}", &xs(&XS));
    assert_eq!(stats.sample_count(), 6);
    let (root, branch, condition, otherwise) = (
        at(&stats, &[]),
        at(&stats, &[0]),
        at(&stats, &[1]),
        at(&stats, &[2]),
    );
    assert_eq!((root.samples(), root.reached()), (6, 6));
    assert_eq!((branch.samples(), branch.reached()), (6, 2));
    assert_eq!(condition.reached(), 6);
    assert_eq!(otherwise.reached(), 4);
    // A node in a branch has the count of the branch.
    assert_eq!(at(&stats, &[0, 0]).reached(), 2);
}

#[test]
fn value_statistics_use_only_the_reached_samples() {
    let stats = collect("{x + 1 if x < 0; otherwise 2x}", &xs(&XS));
    // The otherwise value is 2x for x in 0, 1, 2, 4.
    let otherwise = at(&stats, &[2]).values();
    assert_eq!(otherwise.count(), 4);
    assert_eq!(otherwise.mean(), Some(3.5));
    assert_eq!((otherwise.min(), otherwise.max()), (Some(0.0), Some(8.0)));
}

#[test]
fn value_classes_count_zeros_negatives_and_integers() {
    let stats = collect("x / 2", &xs(&XS));
    let root = at(&stats, &[]);
    // The values are -1, -1/2, 0, 1/2, 1, 2.
    assert_eq!(root.zeros(), 1);
    assert_eq!(root.negatives(), 2);
    assert_eq!(root.integers(), 4);
    assert_eq!(root.histogram().count(), 6);
}

#[test]
fn comparison_records_its_truth_rate_and_margin() {
    let stats = collect("{0 if x < 1; otherwise 1}", &xs(&XS));
    let condition = at(&stats, &[1]);
    // x < 1 is true for -2, -1 and 0.
    assert_eq!(condition.truth_rate(), Some(0.5));
    // The margin is x - 1.
    assert_eq!(condition.margin().count(), 6);
    assert_eq!(condition.margin().min(), Some(-3.0));
    assert_eq!(condition.margin().max(), Some(3.0));
    // A boolean node has no real values.
    assert_eq!(condition.values().count(), 0);
    // A node that is not boolean has no truth rate.
    assert_eq!(at(&stats, &[]).truth_rate(), None);
}

#[test]
fn min_and_max_record_the_selected_operand() {
    let batch = xs(&XS);
    // min(x, 1) selects x for -2, -1, 0 and 1 (a tie selects the left
    // operand), and 1 for 2 and 4.
    assert_eq!(at(&collect("min(x, 1)", &batch), &[]).selection(), &[4, 2]);
    assert_eq!(at(&collect("max(x, 1)", &batch), &[]).selection(), &[3, 3]);
    // Other nodes have no selection.
    assert!(at(&collect("x + 1", &batch), &[]).selection().is_empty());
}

#[test]
fn piecewise_records_the_selected_branch() {
    let stats = collect(
        "{1 if x < 0; 2 if x < 2; 3 if x < 2; otherwise 4}",
        &xs(&XS),
    );
    // The third branch is never selected: the second branch has the same
    // condition.
    assert_eq!(at(&stats, &[]).selection(), &[2, 2, 0, 2]);
}

#[test]
fn distinct_values_are_the_float_values() {
    let stats = collect("{x / 3 - x / 3 if x < 0; otherwise x} + 0 * x", &xs(&XS));
    assert_eq!(at(&stats, &[0, 0]).distinct(), Distinct::One(0.0));
    assert_eq!(at(&stats, &[1]).distinct(), Distinct::One(0.0));
    assert_eq!(at(&stats, &[]).distinct(), Distinct::Many);
    // A node that no sample reaches has no value.
    let unreached = collect("{1 if x > 100; otherwise 2}", &xs(&XS));
    assert_eq!(at(&unreached, &[0]).distinct(), Distinct::None);
    // A boolean value is not a real value.
    assert_eq!(at(&unreached, &[1]).distinct(), Distinct::None);
}

#[test]
fn error_is_counted_at_the_node_where_it_starts() {
    let stats = collect("1 + 1 / x", &xs(&XS));
    let (root, division) = (at(&stats, &[]), at(&stats, &[1]));
    assert_eq!(
        division.errors().collect::<Vec<_>>(),
        vec![(ErrorKind::DivByZero, 1)]
    );
    assert_eq!(division.propagated_errors(), 0);
    assert_eq!(root.errors().count(), 0);
    assert_eq!(root.propagated_errors(), 1);
    assert_eq!(root.error_count(), 1);
    // The sample with the error is reached but has no value.
    assert_eq!((root.reached(), root.values().count()), (6, 5));
    // The operands of the division have a value for each sample.
    assert_eq!(at(&stats, &[1, 1]).values().count(), 6);
}

#[test]
fn each_kind_of_error_has_its_own_count() {
    let stats = collect("sqrt(x) + 1 / x + pow(2, x / 4)", &xs(&XS));
    assert_eq!(
        at(&stats, &[0, 0]).errors().collect::<Vec<_>>(),
        vec![(ErrorKind::NoRealValue, 2)]
    );
    assert_eq!(
        at(&stats, &[0, 1]).errors().collect::<Vec<_>>(),
        vec![(ErrorKind::DivByZero, 1)]
    );
    // x / 4 is an integer only for 0 and 4.
    assert_eq!(
        at(&stats, &[1]).errors().collect::<Vec<_>>(),
        vec![(ErrorKind::NonInteger, 4)]
    );
}

#[test]
fn unknown_variable_and_plus_or_minus_are_errors() {
    let unknown = collect("x + z", &xs(&XS));
    assert_eq!(
        at(&unknown, &[1]).errors().collect::<Vec<_>>(),
        vec![(ErrorKind::UnknownIdent, 6)]
    );
    let multiple = collect("x ± 1", &xs(&XS));
    assert_eq!(
        at(&multiple, &[]).errors().collect::<Vec<_>>(),
        vec![(ErrorKind::Multiple, 6)]
    );
    assert_eq!(at(&multiple, &[0]).values().count(), 6);
}

#[test]
fn sample_with_an_error_has_no_residual() {
    let stats = collect("1 / x", &xs_with(&XS, |_| 1.0));
    assert_eq!(stats.sample_count(), 6);
    assert_eq!(stats.residual_count(), 5);
}

#[test]
fn mean_loss_is_the_mean_of_the_loss_of_the_residuals() {
    let batch = xs_with(&[1.0, 2.0], |x| 3.0 * x);
    // The residuals are 2 and 4.
    let squared = ExprStats::collect(&parse("x"), &batch, Loss::SquaredError);
    assert_eq!(squared.mean_loss(), Some(5.0));
    let absolute = ExprStats::collect(&parse("x"), &batch, Loss::AbsoluteError);
    assert_eq!(absolute.mean_loss(), Some(3.0));
    assert_eq!(absolute.loss(), Loss::AbsoluteError);
}

#[test]
fn batch_with_no_targets_gives_sensitivities_but_no_gradients() {
    let stats = collect("3 * x", &xs(&XS));
    let three = at(&stats, &[0]);
    assert_eq!(stats.mean_loss(), None);
    assert_eq!(stats.residual_count(), 0);
    // The sensitivity of the constant is x.
    assert_eq!(three.sensitivity().count(), 6);
    assert_eq!(three.sensitivity().max(), Some(4.0));
    assert_eq!(three.gradient().count(), 0);
    assert_eq!(three.mean_abs_gradient(), None);
    assert_eq!(three.affine_fit(), None);
    assert_eq!(three.residual_covariance(), None);
}

#[test]
fn gradient_of_a_constant_agrees_with_a_finite_difference_of_the_loss() {
    let batch = xs_with(&XS, |x| 5.0 * x - 2.0);
    let loss = |c: f64| {
        collect(&format!("{c} * x + 1"), &batch)
            .mean_loss()
            .unwrap()
    };
    let h = 0.125;
    // The loss is quadratic in the constant, so the central difference is
    // exact.
    let expected = (loss(3.0 + h) - loss(3.0 - h)) / (2.0 * h);
    let stats = collect("3 * x + 1", &batch);
    assert!(close(
        at(&stats, &[0, 0]).gradient().mean().unwrap(),
        expected
    ));
}

#[test]
fn gradient_statistics_agree_with_their_definitions() {
    let batch = xs_with(&[1.0, 2.0], |x| 3.0 * x);
    let stats = collect("1 * x", &batch);
    // The residuals are 2 and 4. The gradient of the constant is
    // -residual * x: -2 and -8.
    let one = at(&stats, &[0]);
    assert_eq!(one.gradient().mean(), Some(-5.0));
    assert_eq!(one.mean_abs_gradient(), Some(5.0));
    assert!(close(one.gradient().sum_of_squares(), 68.0));
    // The value of the constant is 1.
    assert_eq!(one.mean_gradient_times_value(), Some(-5.0));
    // The mean is -5 and the standard error is 3 / sqrt(2).
    assert!(close(
        one.gradient_signal_to_noise().unwrap(),
        -5.0 / (3.0 / 2f64.sqrt())
    ));
}

#[test]
fn absolute_error_gradient_has_the_sign_of_the_residual() {
    let batch = xs_with(&[1.0, 2.0, 3.0], |x| x + 10.0);
    let stats = ExprStats::collect(&parse("x + 0"), &batch, Loss::AbsoluteError);
    let gradient = at(&stats, &[1]).gradient();
    assert_eq!((gradient.min(), gradient.max()), (Some(-1.0), Some(-1.0)));
}

#[test]
fn node_under_a_condition_has_no_gradient() {
    let stats = collect("{x if x < 1; otherwise 0}", &xs_with(&XS, |x| x));
    assert_eq!(at(&stats, &[1, 1]).gradient().count(), 0);
    assert_eq!(at(&stats, &[1, 1]).sensitivity().count(), 0);
    // The body has a gradient for the samples that select it.
    assert_eq!(at(&stats, &[0]).gradient().count(), 3);
}

#[test]
fn affine_fit_of_the_root_is_the_linear_regression_of_the_target() {
    let stats = collect("x", &xs_with(&XS, |x| 3.0 * x + 1.0));
    let fit = at(&stats, &[]).affine_fit().unwrap();
    // The node becomes offset + (1 + scale) * x.
    assert!(close(fit.offset, 1.0));
    assert!(close(fit.scale, 2.0));
    // The fit removes all of the squared error.
    let sum_of_squares = 2.0 * stats.mean_loss().unwrap() * stats.residual_count() as f64;
    assert!(close(fit.gain, sum_of_squares));
}

#[test]
fn affine_fit_of_a_constant_has_only_an_offset() {
    let stats = collect("x + 1", &xs_with(&XS, |x| x + 4.0));
    let fit = at(&stats, &[1]).affine_fit().unwrap();
    assert!(close(fit.offset, 3.0));
    assert_eq!(fit.scale, 0.0);
}

/// Returns the sum of the squares of the residuals.
fn sum_of_squares(stats: &ExprStats) -> f64 {
    2.0 * stats.mean_loss().unwrap() * stats.residual_count() as f64
}

#[test]
fn quadratic_fit_of_the_root_is_the_quadratic_regression_of_the_target() {
    let stats = collect("x", &xs_with(&XS, |x| 0.5 * x * x + 3.0 * x + 1.0));
    let node = at(&stats, &[]);
    let fit = node.quadratic_fit().unwrap();
    // The node becomes offset + (1 + scale) * x + curvature * x^2.
    assert!(close(fit.offset, 1.0));
    assert!(close(fit.scale, 2.0));
    assert!(close(fit.curvature, 0.5));
    // The fit removes all of the squared error.
    assert!(close(fit.gain, sum_of_squares(&stats)));
    // The curvature gain is the gain that the affine fit does not give.
    assert!(fit.curvature_gain > 0.0);
    assert!(close(
        fit.curvature_gain,
        fit.gain - node.affine_fit().unwrap().gain
    ));
}

#[test]
fn quadratic_fit_of_a_linear_error_has_no_curvature() {
    let stats = collect("x", &xs_with(&XS, |x| 3.0 * x + 1.0));
    let fit = at(&stats, &[]).quadratic_fit().unwrap();
    assert!(close(fit.offset, 1.0));
    assert!(close(fit.scale, 2.0));
    assert!(fit.curvature.abs() < 1e-9);
    assert!(fit.curvature_gain < 1e-9 * fit.gain);
}

#[test]
fn quadratic_fit_of_a_constant_has_only_an_offset() {
    let stats = collect("x + 1", &xs_with(&XS, |x| x * x + 4.0));
    let fit = at(&stats, &[1]).quadratic_fit().unwrap();
    assert!(close(
        fit.offset,
        at(&stats, &[1]).affine_fit().unwrap().offset
    ));
    assert_eq!(
        (fit.scale, fit.curvature, fit.curvature_gain),
        (0.0, 0.0, 0.0)
    );
}

#[test]
fn quadratic_fit_of_a_node_with_two_values_is_the_affine_fit() {
    let batch = xs_with(&[1.0, 1.0, 3.0, 3.0, 3.0], |x| x * x * x);
    let stats = collect("x", &batch);
    let node = at(&stats, &[]);
    let (quadratic, affine) = (node.quadratic_fit().unwrap(), node.affine_fit().unwrap());
    assert!(close(quadratic.offset, affine.offset));
    assert!(close(quadratic.scale, affine.scale));
    assert!(close(quadratic.gain, affine.gain));
    assert_eq!((quadratic.curvature, quadratic.curvature_gain), (0.0, 0.0));
}

#[test]
fn quadratic_fit_uses_the_sensitivity_of_the_node() {
    // A change d to the node `x + 0` changes the root by 2d.
    let stats = collect("2 * (x + 0)", &xs_with(&XS, |x| 2.0 * x + x * x + 6.0));
    let fit = at(&stats, &[1]).quadratic_fit().unwrap();
    assert!(close(fit.offset, 3.0));
    assert!(fit.scale.abs() < 1e-9);
    assert!(close(fit.curvature, 0.5));
}

#[test]
fn quadratic_fit_is_accurate_for_large_values_that_change_little() {
    // The fourth power of the value is near 1e24, and the values cover a
    // range of 6.
    let centre = 1e6;
    let values: Vec<f64> = XS.iter().map(|x| centre + x).collect();
    let stats = collect("x", &xs_with(&values, |x| x + (x - centre) * (x - centre)));
    let fit = at(&stats, &[]).quadratic_fit().unwrap();
    assert!((fit.curvature - 1.0).abs() < 1e-6);
    assert!((fit.gain - sum_of_squares(&stats)).abs() < 1e-6 * fit.gain);
    assert!(fit.curvature_gain > 0.1 * fit.gain);
}

#[test]
fn quadratic_fit_needs_targets() {
    assert_eq!(at(&collect("x + 1", &xs(&XS)), &[0]).quadratic_fit(), None);
}

#[test]
fn affine_fit_uses_the_sensitivity_of_the_node() {
    // A change d to the node `x + 0` changes the root by 2d.
    let stats = collect("2 * (x + 0)", &xs_with(&XS, |x| 2.0 * x + 6.0));
    let fit = at(&stats, &[1]).affine_fit().unwrap();
    assert!(close(fit.offset, 3.0));
    assert!(fit.scale.abs() < 1e-9);
}

#[test]
fn residual_correlation_shows_a_missing_term() {
    // The target has a term in x that the expression does not have.
    let stats = collect("1 + 0 * x", &xs_with(&XS, |x| 1.0 + 2.0 * x));
    let x = at(&stats, &[1, 1]);
    assert!(close(x.residual_correlation().unwrap(), 1.0));
    assert!(x.residual_covariance().unwrap() > 0.0);
    // The constant has no variance, so it has no correlation.
    assert_eq!(at(&stats, &[0]).residual_correlation(), None);
}

#[test]
fn binned_residual_gives_the_mean_residual_for_each_range() {
    let stats = collect(
        "0 * x",
        &xs_with(&[-3.0, -3.0, 5.0], |x| x.signum() * x * x),
    );
    let bins: Vec<(u64, f64)> = at(&stats, &[1])
        .binned_residual()
        .bins()
        .map(|(_, count, mean)| (count, mean))
        .collect();
    assert_eq!(bins, vec![(2, -9.0), (1, 25.0)]);
}

#[test]
fn cancellation_ratio_is_small_for_operands_that_are_almost_equal() {
    let batch = Batch::new([("x", vec![1.0, 1.0 + 1e-9]), ("y", vec![3.0, 1.0])]).unwrap();
    let stats = collect("x - y", &batch);
    let ratios = at(&stats, &[]).cancellation();
    assert_eq!(ratios.count(), 2);
    assert_eq!(ratios.max(), Some(0.5));
    assert!(ratios.min().unwrap() < 1e-9);
    // A sum of operands with the same sign does not cancel.
    assert_eq!(
        at(&collect("x + y", &batch), &[]).cancellation().min(),
        Some(1.0)
    );
}

#[test]
fn cancellation_to_exactly_zero_is_not_counted() {
    let stats = collect("x - x", &xs(&[1.0, 2.0]));
    assert_eq!(at(&stats, &[]).cancellation().count(), 0);
}

#[test]
fn rounding_error_grows_through_a_cancellation() {
    let batch = Batch::new([("x", vec![1.0 + 1e-6]), ("y", vec![1.0])]).unwrap();
    let error = |expr: &str| {
        at(&collect(expr, &batch), &[])
            .rounding_error()
            .max()
            .unwrap()
    };
    assert!(error("(x - y) * (x + y)") < 1e-15);
    assert!(error("x * x - y * y") > 1e-11);
}

#[test]
fn merge_agrees_with_one_batch() {
    let expr = "{2 * x + 1 if x < 1; otherwise min(x, 3) / (x - 2)}";
    let target = |x: f64| x * x;
    let whole = collect(expr, &xs_with(&XS, target));
    let (left, right) = XS.split_at(2);
    let merged = collect(expr, &xs_with(left, target))
        .merge(&collect(expr, &xs_with(right, target)))
        .unwrap();
    assert_eq!(merged.sample_count(), whole.sample_count());
    assert_eq!(merged.residual_count(), whole.residual_count());
    assert!(close(
        merged.mean_loss().unwrap(),
        whole.mean_loss().unwrap()
    ));
    whole
        .iter()
        .zip(merged.iter())
        .for_each(|((_, a), (_, b))| {
            assert_eq!(a.reached(), b.reached());
            assert_eq!(a.error_count(), b.error_count());
            assert_eq!(
                a.errors().collect::<Vec<_>>(),
                b.errors().collect::<Vec<_>>()
            );
            assert_eq!(a.selection(), b.selection());
            assert_eq!(a.distinct(), b.distinct());
            assert_eq!(a.histogram(), b.histogram());
            assert_eq!(a.truth_rate(), b.truth_rate());
            assert_eq!(a.values().count(), b.values().count());
            let same = |x: Option<f64>, y: Option<f64>| match (x, y) {
                (Some(x), Some(y)) => close(x, y),
                (x, y) => x == y,
            };
            assert!(same(a.values().mean(), b.values().mean()));
            assert!(same(a.values().variance(), b.values().variance()));
            assert!(same(a.gradient().mean(), b.gradient().mean()));
            assert!(same(a.residual_covariance(), b.residual_covariance()));
            assert!(same(
                a.affine_fit().map(|f| f.gain),
                b.affine_fit().map(|f| f.gain)
            ));
            assert!(same(
                a.quadratic_fit().map(|f| f.gain),
                b.quadratic_fit().map(|f| f.gain)
            ));
            assert!(same(
                a.quadratic_fit().map(|f| f.curvature),
                b.quadratic_fit().map(|f| f.curvature)
            ));
        });
}

#[test]
fn merge_rejects_different_expressions_and_losses() {
    let batch = xs(&XS);
    let stats = collect("x + 1", &batch);
    assert_eq!(
        stats.clone().merge(&collect("x + 2", &batch)),
        Err(MergeError::ExpressionMismatch)
    );
    let absolute = ExprStats::collect(&parse("x + 1"), &batch, Loss::AbsoluteError);
    assert_eq!(stats.merge(&absolute), Err(MergeError::LossMismatch));
}

#[test]
fn statistics_describe_only_their_expression() {
    let stats = collect("x + 1", &xs(&XS));
    assert!(stats.describes(&parse("x + 1")));
    assert!(!stats.describes(&parse("x + 2")));
}

#[test]
fn unknown_node_has_no_statistics() {
    let small = collect("x", &xs(&XS));
    let large = collect("x + 1 + 2", &xs(&XS));
    assert!(small.node(id_at(&large, &[1])).is_none());
}

#[test]
fn empty_batch_gives_empty_statistics() {
    let stats = collect("x + 1", &xs(&[]));
    assert_eq!(stats.sample_count(), 0);
    assert_eq!(stats.mean_loss(), None);
    assert_eq!(at(&stats, &[]).reached(), 0);
    assert_eq!(at(&stats, &[]).values().mean(), None);
}

#[test]
fn interval_range_contains_the_observed_values() {
    let n = parse("x * x - 3");
    let batch = xs(&XS);
    let (lower, upper) = interval_range(&n, &batch).unwrap();
    let observed = at(&collect("x * x - 3", &batch), &[]).values().to_owned();
    assert!(lower <= observed.min().unwrap() && observed.max().unwrap() <= upper);
}

#[test]
fn interval_range_is_none_when_it_is_not_known() {
    assert_eq!(interval_range(&parse("x + 1"), &xs(&[])), None);
    // The batch has no range for z.
    assert_eq!(interval_range(&parse("z + 1"), &xs(&XS)), None);
}

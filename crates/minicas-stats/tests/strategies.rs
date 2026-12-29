//! Tests of the functions that propose changes to an expression, and of
//! the flow from statistics to a better expression.
use minicas_core::ast::Node;
use minicas_stats::{
    Batch, BatchTrace, ConstantForm, ErrorKind, ExprStats, FitOptions, HealthLimits, Loss,
    Parameters, ProposalKind, PruneOptions, StrategyError, WarningKind, affine_corrections,
    curvature_blame, fit_constants, health, log_space_candidates, prune, rank_blame,
    resample_weights, residual_splits, select_form, tune_thresholds,
};

fn parse(s: &str) -> Node {
    s.parse().unwrap()
}

fn xs(values: &[f64]) -> Batch {
    Batch::new([("x", values.to_vec())]).unwrap()
}

fn xs_with(values: &[f64], f: impl Fn(f64) -> f64) -> Batch {
    let targets = values.iter().map(|x| f(*x)).collect();
    xs(values).with_targets(targets).unwrap()
}

fn collect(expr: &Node, batch: &Batch) -> ExprStats {
    ExprStats::collect(expr, batch, Loss::SquaredError)
}

fn mean_loss(expr: &Node, batch: &Batch) -> f64 {
    collect(expr, batch).mean_loss().unwrap()
}

/// Returns the value of the expression for each sample, or `None` for an
/// error.
fn values(expr: &Node, batch: &Batch) -> Vec<Option<f64>> {
    batch
        .column("x")
        .unwrap()
        .iter()
        .map(|x| {
            let ctx = [("x", minicas_core::TyValue::try_from(*x).unwrap())];
            expr.finite_eval(&ctx).ok().and_then(|v| v.to_f64())
        })
        .collect()
}

/// Applies each proposal of [prune]. No proposal is inside another, so
/// the paths of the other proposals stay valid.
fn pruned(expr: &Node, batch: &Batch) -> Node {
    prune(expr, &collect(expr, batch), &PruneOptions::default())
        .unwrap()
        .iter()
        .try_fold(expr.clone(), |n, proposal| proposal.apply(&n))
        .unwrap()
}

const XS: [f64; 7] = [-3.0, -2.0, -1.0, 0.5, 1.0, 2.0, 4.0];

#[test]
fn functions_reject_stale_statistics() {
    let stats = collect(&parse("x + 1"), &xs(&XS));
    let other = parse("x + 2");
    assert_eq!(
        affine_corrections(&other, &stats, 0.0),
        Err(StrategyError::StaleStatistics)
    );
    assert_eq!(
        prune(&other, &stats, &PruneOptions::default()),
        Err(StrategyError::StaleStatistics)
    );
    assert_eq!(
        log_space_candidates(&other, &stats),
        Err(StrategyError::StaleStatistics)
    );
}

#[test]
fn blame_is_empty_without_targets() {
    assert!(rank_blame(&collect(&parse("x + 1"), &xs(&XS))).is_empty());
}

#[test]
fn blame_is_ordered_by_gain() {
    let n = parse("2 * x + |x|");
    let blame = rank_blame(&collect(&n, &xs_with(&XS, |x| 2.0 * x + 3.0 * x.abs())));
    assert!(!blame.is_empty());
    assert!(
        blame
            .windows(2)
            .all(|w| w[0].predicted_gain >= w[1].predicted_gain)
    );
}

#[test]
fn blame_finds_the_term_that_is_wrong() {
    // The term |x| needs the factor 3. The term 2 * x is right.
    let n = parse("2 * x + |x|");
    let stats = collect(&n, &xs_with(&XS, |x| 2.0 * x + 3.0 * x.abs()));
    let blame = rank_blame(&stats);
    let gain_of = |path: [usize; 1]| {
        let id = stats.index().id_at(path).unwrap();
        blame.iter().find(|b| b.id == id).unwrap().predicted_gain
    };
    assert!((gain_of([1]) - stats.mean_loss().unwrap()).abs() < 1e-9);
    assert!(gain_of([0]) < 0.9 * gain_of([1]));
}

/// Returns a batch with each pair of a value of `x` and a value of `z`,
/// and the targets `f(x, z)`. The two variables are independent.
fn grid(xs: &[f64], zs: &[f64], f: impl Fn(f64, f64) -> f64) -> Batch {
    let pairs = || xs.iter().flat_map(|x| zs.iter().map(move |z| (*x, *z)));
    Batch::new([
        ("x", pairs().map(|(x, _)| x).collect::<Vec<_>>()),
        ("z", pairs().map(|(_, z)| z).collect()),
    ])
    .unwrap()
    .with_targets(pairs().map(|(x, z)| f(x, z)).collect())
    .unwrap()
}

/// Returns the expression with its constants fitted to the batch.
fn fitted(expr: &str, batch: &Batch) -> Node {
    let n = parse(expr);
    fit_constants(&BatchTrace::collect(&n, batch), &FitOptions::default())
        .unwrap()
        .expr
}

/// Returns the predicted gain of the node at the path.
fn gain_at(stats: &ExprStats, blame: &[minicas_stats::Blame], path: &[usize]) -> f64 {
    let id = stats.index().id_at(path.iter().copied()).unwrap();
    blame.iter().find(|b| b.id == id).unwrap().predicted_gain
}

const GRID_XS: [f64; 6] = [0.25, 1.0, 2.25, 4.0, 6.25, 9.0];
const GRID_ZS: [f64; 5] = [-2.0, -1.0, 0.0, 1.0, 3.0];

#[test]
fn curvature_blame_is_empty_without_targets() {
    assert!(curvature_blame(&collect(&parse("x + 1"), &xs(&XS))).is_empty());
}

#[test]
fn curvature_blame_finds_the_node_with_the_wrong_shape_after_a_fit() {
    // The best line for the square root of x. The constants give `x` an
    // offset and a scale.
    let batch = grid(&GRID_XS, &GRID_ZS, |x, z| x.sqrt() + z);
    let n = fitted("1 * x + 1 + z", &batch);
    let stats = collect(&n, &batch);
    let (x, z) = ([0, 0, 1], [1]);

    // An offset and a scale of `x` decrease no error.
    let loss = stats.mean_loss().unwrap();
    assert!(loss > 1e-3);
    assert!(gain_at(&stats, &rank_blame(&stats), &x) < 1e-9 * loss);

    let blame = curvature_blame(&stats);
    assert!(gain_at(&stats, &blame, &x) > 0.5 * loss);
    assert!(gain_at(&stats, &blame, &x) > 10.0 * gain_at(&stats, &blame, &z));
    assert!(
        blame
            .windows(2)
            .all(|w| w[0].predicted_gain >= w[1].predicted_gain)
    );
}

#[test]
fn curvature_blame_is_zero_for_a_node_with_the_correct_shape() {
    // The term with `x` is correct after the fit. The term `z` must be
    // the absolute value of `z`.
    let batch = grid(&GRID_XS, &GRID_ZS, |x, z| 0.5 * x * x + z.abs());
    let n = fitted("1 * pow(x, 2) + 1 + z", &batch);
    let stats = collect(&n, &batch);
    let (square, z) = ([0, 0, 1], [1]);

    let loss = stats.mean_loss().unwrap();
    assert!(loss > 1e-3);
    let blame = curvature_blame(&stats);
    assert!(gain_at(&stats, &blame, &square) < 1e-9 * loss);
    let z_gain = gain_at(&stats, &blame, &z);
    assert!(z_gain > 0.2 * loss, "{z_gain} {loss}");
}

#[test]
fn affine_correction_removes_a_linear_error() {
    let n = parse("2 * x + |x|");
    let batch = xs_with(&XS, |x| 2.0 * x + 3.0 * x.abs() - 1.0);
    let before = mean_loss(&n, &batch);
    let proposals = affine_corrections(&n, &collect(&n, &batch), 1e-12).unwrap();
    let best = &proposals[0];
    assert!(matches!(best.kind, ProposalKind::AffineCorrection { .. }));
    // The node |x| becomes -1 + 3 * |x|.
    let corrected = Node::constant(-1) + Node::constant(3) * parse("|x|");
    assert_eq!(best.apply(&n), Some(parse("2 * x") + corrected));
    let after = mean_loss(&best.apply(&n).unwrap(), &batch);
    assert!(after < 1e-18);
    assert!((best.gain().unwrap() - (before - after)).abs() < 1e-9);
}

#[test]
fn affine_correction_of_a_constant_is_a_new_constant() {
    let n = parse("x + 1");
    let batch = xs_with(&XS, |x| x + 4.0);
    let stats = collect(&n, &batch);
    let constant = stats
        .index()
        .path(stats.index().id_at([1]).unwrap())
        .unwrap();
    let proposal = affine_corrections(&n, &stats, 0.0)
        .unwrap()
        .into_iter()
        .find(|p| p.path == *constant)
        .unwrap();
    assert_eq!(proposal.apply(&n), Some(parse("x + 4")));
}

#[test]
fn affine_correction_respects_the_minimum_gain() {
    let n = parse("x + 1");
    let batch = xs_with(&XS, |x| x + 1.001);
    let stats = collect(&n, &batch);
    assert!(!affine_corrections(&n, &stats, 0.0).unwrap().is_empty());
    assert!(affine_corrections(&n, &stats, 1.0).unwrap().is_empty());
}

#[test]
fn affine_correction_has_nothing_to_do_for_an_exact_expression() {
    let n = parse("2 * x + 1");
    let stats = collect(&n, &xs_with(&XS, |x| 2.0 * x + 1.0));
    assert!(affine_corrections(&n, &stats, 0.0).unwrap().is_empty());
}

#[test]
fn prune_replaces_a_subexpression_with_one_value() {
    let n = parse("x + (|x| - |x|) * 7");
    let proposals = prune(&n, &collect(&n, &xs(&XS)), &PruneOptions::default()).unwrap();
    // Only the outer node with one value gets a proposal.
    assert_eq!(proposals.len(), 1);
    assert_eq!(proposals[0].kind, ProposalKind::ConstantValue);
    assert_eq!(proposals[0].gain(), None);
    assert_eq!(proposals[0].apply(&n), Some(parse("x + 0")));
}

#[test]
fn prune_gives_a_constant_the_exact_value_of_the_float() {
    // 1/3 has no exact float. The constant is the float nearest to 1/3.
    let n = parse("x + (x + 5) / (3 * x + 15)");
    let third = minicas_core::TyValue::try_from(1.0 / 3.0).unwrap();
    let expected = Node::var("x") + Node::constant(third);
    assert_eq!(pruned(&n, &xs(&XS)), expected);
}

#[test]
fn prune_gives_a_constant_the_simplest_fraction_on_request() {
    let n = parse("x + (x + 5) / (3 * x + 15)");
    let options = PruneOptions {
        constants: ConstantForm::SimplestFraction {
            max_denominator: 1000,
        },
    };
    let proposals = prune(&n, &collect(&n, &xs(&XS)), &options).unwrap();
    let expected = Node::var("x") + Node::constant(num_rational(1, 3));
    assert_eq!(proposals[0].apply(&n), Some(expected));
}

#[test]
fn prune_keeps_the_float_with_no_fraction_below_the_denominator_limit() {
    // The subexpression is 1/7 for each sample.
    let n = parse("x + (x + 5) / (7 * x + 35)");
    let options = PruneOptions {
        constants: ConstantForm::SimplestFraction { max_denominator: 5 },
    };
    let proposals = prune(&n, &collect(&n, &xs(&XS)), &options).unwrap();
    let seventh = minicas_core::TyValue::try_from(1.0 / 7.0).unwrap();
    let expected = Node::var("x") + Node::constant(seventh);
    assert_eq!(proposals[0].apply(&n), Some(expected));
}

/// Returns a batch of unit vectors `(ux, uy)` in the plane, and the
/// variable `y`.
fn unit_vectors() -> Batch {
    let angles: Vec<f64> = (0..200).map(|i| f64::from(i) * 0.0317).collect();
    Batch::new([
        ("ux", angles.iter().map(|a| a.cos()).collect()),
        ("uy", angles.iter().map(|a| a.sin()).collect()),
        ("y", angles.clone()),
    ])
    .unwrap()
}

#[test]
fn prune_replaces_a_subexpression_with_values_that_differ_by_rounding() {
    let n = parse("y * pow(1.62 * sqrt(pow(ux, 2) + pow(uy, 2) - 0.0017), -12)");
    let batch = unit_vectors();
    let stats = collect(&n, &batch);
    // The sum is near 1 for each sample, but not exactly 1.
    let sum = stats.index().id_at([1, 0, 1, 0, 0]).unwrap();
    assert_eq!(
        stats.node(sum).unwrap().distinct(),
        minicas_stats::Distinct::Many
    );

    // The whole factor becomes one constant.
    let proposals = prune(&n, &stats, &PruneOptions::default()).unwrap();
    assert_eq!(proposals.len(), 1);
    assert_eq!(proposals[0].kind, ProposalKind::ConstantValue);
    let factor = proposals[0]
        .apply(&n)
        .and_then(|pruned| pruned.as_binary().map(|b| b.rhs().clone()))
        .and_then(|rhs| rhs.as_const().and_then(|c| c.value().to_f64()))
        .unwrap();
    let exact = (1.62f64 * (1.0f64 - 0.0017).sqrt()).powi(-12);
    assert!(
        (factor - exact).abs() <= 1e-15 * exact,
        "{factor} is not {exact}"
    );
}

/// Returns the subexpression `(x + 0.1) - x`. Its value is 0.1 for each
/// sample, but each sample rounds differently.
const ROUNDED_TENTH: &str = "x * ((x + 0.1) - x)";

#[test]
fn values_that_differ_by_rounding_are_one_value() {
    let n = parse(ROUNDED_TENTH);
    let stats = collect(&n, &xs(&XS));
    let tenth = stats.index().id_at([1]).unwrap();
    let node = stats.node(tenth).unwrap();
    assert_eq!(node.distinct(), minicas_stats::Distinct::Many);
    assert_ne!(node.values().min(), node.values().max());

    let proposals = prune(&n, &stats, &PruneOptions::default()).unwrap();
    assert_eq!(proposals.len(), 1);
    assert_eq!(proposals[0].kind, ProposalKind::ConstantValue);
    assert_eq!(
        proposals[0].path,
        stats.index().path(tenth).unwrap().clone()
    );
}

#[test]
fn constant_for_values_that_differ_by_rounding_is_their_mean() {
    let n = parse(ROUNDED_TENTH);
    let stats = collect(&n, &xs(&XS));
    let mean = stats
        .node(stats.index().id_at([1]).unwrap())
        .unwrap()
        .values()
        .mean()
        .unwrap();
    let expected = Node::var("x") * Node::constant(minicas_core::TyValue::try_from(mean).unwrap());
    assert_eq!(pruned(&n, &xs(&XS)), expected);
}

#[test]
fn constant_for_values_that_differ_by_rounding_can_be_a_fraction() {
    let n = parse(ROUNDED_TENTH);
    let options = PruneOptions {
        constants: ConstantForm::SimplestFraction {
            max_denominator: 1000,
        },
    };
    let proposals = prune(&n, &collect(&n, &xs(&XS)), &options).unwrap();
    let expected = Node::var("x") * Node::constant(num_rational(1, 10));
    assert_eq!(proposals[0].apply(&n), Some(expected));
}

#[test]
fn prune_keeps_the_value_of_each_sample_within_rounding() {
    let n =
        parse("x * ((x + 0.1) - x) + y * pow(1.62 * sqrt(pow(ux, 2) + pow(uy, 2) - 0.0017), -12)");
    let batch = unit_vectors();
    let batch = Batch::new([
        ("x", batch.column("y").unwrap().to_vec()),
        ("y", batch.column("y").unwrap().to_vec()),
        ("ux", batch.column("ux").unwrap().to_vec()),
        ("uy", batch.column("uy").unwrap().to_vec()),
    ])
    .unwrap();
    let pruned = prune(&n, &collect(&n, &batch), &PruneOptions::default())
        .unwrap()
        .iter()
        .try_fold(n.clone(), |n, proposal| proposal.apply(&n))
        .unwrap();
    assert!(pruned.iter().count() < n.iter().count());
    let (before, after) = (collect(&n, &batch), collect(&pruned, &batch));
    let root = |stats: &ExprStats| *stats.node(stats.index().root()).unwrap().values();
    let (before, after) = (root(&before), root(&after));
    let close = |a: f64, b: f64| (a - b).abs() <= 1e-13 * a.abs().max(b.abs());
    assert!(close(before.mean().unwrap(), after.mean().unwrap()));
    assert!(close(before.min().unwrap(), after.min().unwrap()));
    assert!(close(before.max().unwrap(), after.max().unwrap()));
}

#[test]
fn prune_keeps_a_subexpression_with_a_spread_above_the_rounding_error() {
    // The values differ by about 1e-13 of their magnitude. The rounding
    // error is much smaller.
    let n = parse("x * (1 + x * 0.0000000000001)");
    assert!(
        prune(&n, &collect(&n, &xs(&XS)), &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn prune_keeps_a_subexpression_with_a_small_spread() {
    // The values differ by about 1e-9, which is much more than the
    // rounding error.
    let n = parse("x * (1 + x * 0.000000001)");
    assert!(
        prune(&n, &collect(&n, &xs(&XS)), &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
}

/// Returns the exact value of the fraction.
fn num_rational(numerator: i32, denominator: i32) -> minicas_core::TyValue {
    let ctx: [(&str, minicas_core::TyValue); 0] = [];
    parse(&format!("{numerator} / {denominator}"))
        .finite_eval(&ctx)
        .unwrap()
}

#[test]
fn prune_replaces_min_and_max_with_the_selected_operand() {
    let n = parse("min(x, 10) + max(x, -10) + min(x, 0)");
    assert_eq!(pruned(&n, &xs(&XS)), parse("x + x + min(x, 0)"));
}

#[test]
fn prune_removes_the_branches_that_no_sample_selects() {
    let n = parse("{1 if x < -100; 2 * x if x < 0; 3 if x > 100; otherwise x}");
    let proposals = prune(&n, &collect(&n, &xs(&XS)), &PruneOptions::default()).unwrap();
    assert_eq!(proposals.len(), 1);
    assert_eq!(proposals[0].kind, ProposalKind::UnreachedBranch);
    assert_eq!(
        proposals[0].apply(&n),
        Some(parse("{2 * x if x < 0; otherwise x}"))
    );
}

#[test]
fn prune_replaces_a_piecewise_function_that_uses_only_the_otherwise_value() {
    let n = parse("{1 if x < -100; otherwise x * x}");
    assert_eq!(pruned(&n, &xs(&XS)), parse("x * x"));
}

#[test]
fn prune_replaces_a_piecewise_function_that_uses_one_branch() {
    let n = parse("{1 if x < -100; x + 1 if x < 100; otherwise 2 * x}");
    assert_eq!(pruned(&n, &xs(&XS)), parse("x + 1"));
}

#[test]
fn prune_keeps_an_otherwise_value_when_two_branches_are_used() {
    // No sample selects the otherwise value, but a piecewise function
    // must have one.
    let n = parse("{x if x < 0; 2 * x if x < 100; otherwise 3}");
    assert!(
        prune(&n, &collect(&n, &xs(&XS)), &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn prune_does_not_replace_a_condition_with_a_constant() {
    // The condition `x < 100` is true for each sample of the second
    // branch. The proposal removes branches, and leaves conditions.
    let n = parse("{x if x < 0; 2 * x if x < 100; otherwise 3}");
    let stats = collect(&n, &xs(&XS));
    assert_eq!(
        stats
            .node(stats.index().id_at([3]).unwrap())
            .unwrap()
            .truth_rate(),
        Some(1.0)
    );
    assert!(
        prune(&n, &stats, &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn prune_makes_no_proposal_for_a_node_with_an_error() {
    // min always selects x, but the node has an error for x = 0.
    let n = parse("min(1 / x, 1000)");
    let batch = xs(&[0.0, 1.0, 2.0]);
    assert!(
        prune(&n, &collect(&n, &batch), &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn prune_keeps_the_value_of_each_sample() {
    let n = parse(
        "{x - 100 if x > 50; max(x, -5) * 2 if x < 0; otherwise min(x, 9) + (x - x)} + |x| / |x|",
    );
    let batch = xs(&XS);
    let result = pruned(&n, &batch);
    assert_ne!(result, n);
    assert_eq!(values(&result, &batch), values(&n, &batch));
    assert!(result.iter().count() < n.iter().count());
}

#[test]
fn threshold_tuning_needs_targets() {
    assert_eq!(
        tune_thresholds(
            &BatchTrace::collect(&parse("{0 if x < 0; otherwise 1}"), &xs(&XS)),
            Loss::SquaredError
        ),
        Err(StrategyError::NoTargets)
    );
}

#[test]
fn threshold_tuning_moves_a_constant_to_the_best_position() {
    let n = parse("{0 if x < 0; otherwise 10}");
    let batch = xs_with(&XS, |x| if x < 1.5 { 0.0 } else { 10.0 });
    let proposals = tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError).unwrap();
    assert!(matches!(proposals[0].kind, ProposalKind::Threshold { .. }));
    let tuned = proposals[0].apply(&n).unwrap();
    // The new threshold is between the samples 1 and 2.
    assert_eq!(tuned, parse("{0 if x < 1.5; otherwise 10}"));
    assert_eq!(mean_loss(&tuned, &batch), 0.0);
    assert_eq!(proposals[0].gain(), Some(mean_loss(&n, &batch)));
}

#[test]
fn threshold_tuning_tries_each_gap_between_the_margins() {
    // The best threshold is between the samples 69 and 70. The threshold
    // 69.5 puts one sample on the wrong side.
    let values: Vec<f64> = (0..100).map(f64::from).collect();
    let batch = xs_with(&values, |x| if x < 70.0 { 0.0 } else { 10.0 });
    (0..100).map(|i| f64::from(i) + 0.5).for_each(|start| {
        let n = parse(&format!("{{0 if x < {start}; otherwise 10}}"));
        let proposals =
            tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError).unwrap();
        let tuned = proposals
            .first()
            .and_then(|proposal| proposal.apply(&n))
            .unwrap_or(n);
        assert_eq!(mean_loss(&tuned, &batch), 0.0, "{start}");
    });
}

#[test]
fn threshold_tuning_keeps_the_residual_of_each_sample() {
    // A smaller threshold gives a smaller mean loss, but the square root
    // of a negative x has no real value.
    let n = parse("{0 if x < 0; otherwise sqrt(x) * 0 + 10}");
    let batch = xs_with(&XS, |_| 10.0);
    assert!(
        tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn threshold_tuning_handles_a_greater_than_comparison() {
    let n = parse("{10 if x > 3; otherwise 0}");
    let batch = xs_with(&XS, |x| if x > -1.5 { 10.0 } else { 0.0 });
    let proposals = tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError).unwrap();
    let tuned = proposals[0].apply(&n).unwrap();
    assert_eq!(mean_loss(&tuned, &batch), 0.0);
}

#[test]
fn threshold_tuning_shifts_an_operand_that_is_not_a_constant() {
    let n = parse("{0 if x < x * 0; otherwise 10}");
    let batch = xs_with(&XS, |x| if x < 1.5 { 0.0 } else { 10.0 });
    let proposals = tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError).unwrap();
    let tuned = proposals[0].apply(&n).unwrap();
    assert_eq!(tuned, parse("{0 if x < x * 0 + 1.5; otherwise 10}"));
    assert_eq!(mean_loss(&tuned, &batch), 0.0);
}

#[test]
fn threshold_tuning_can_make_a_condition_always_true() {
    let n = parse("{5 if x < 0; otherwise 10}");
    let batch = xs_with(&XS, |_| 5.0);
    let proposals = tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError).unwrap();
    assert_eq!(mean_loss(&proposals[0].apply(&n).unwrap(), &batch), 0.0);
}

#[test]
fn threshold_tuning_makes_no_proposal_for_a_threshold_that_is_right() {
    let n = parse("{0 if x < 0; otherwise 10}");
    let batch = xs_with(&XS, |x| if x < 0.0 { 0.0 } else { 10.0 });
    assert!(
        tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn threshold_tuning_ignores_an_equality() {
    let n = parse("{0 if x == 1; otherwise 10}");
    let batch = xs_with(&XS, |_| 0.0);
    assert!(
        tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn residual_split_finds_the_value_where_the_error_changes_sign() {
    // The target is 2x below 1 and 2x + 6 from 1.
    let n = parse("2 * x + 3");
    let batch = xs_with(&XS, |x| if x < 1.0 { 2.0 * x } else { 2.0 * x + 6.0 });
    let stats = collect(&n, &batch);
    let x = stats.index().id_at([0, 1]).unwrap();
    let split = residual_splits(&stats)
        .into_iter()
        .find(|s| s.id == x)
        .unwrap();
    assert!(0.5 < split.at && split.at <= 1.0);
    assert_eq!((split.below, split.above), (-3.0, 3.0));
    // An offset for each side removes all of the error. One offset for
    // the 7 samples removes half of the square of the mean residual, 3/7.
    let one_offset = 0.5 * (3.0f64 / 7.0).powi(2);
    assert!((split.gain - (stats.mean_loss().unwrap() - one_offset)).abs() < 1e-9);
}

#[test]
fn residual_split_is_absent_when_the_error_has_one_sign() {
    let n = parse("2 * x");
    let stats = collect(&n, &xs_with(&XS, |x| 2.0 * x + 1.0));
    assert!(residual_splits(&stats).is_empty());
}

#[test]
fn health_has_no_warnings_for_a_stable_expression() {
    let n = parse("x * x + 1");
    assert!(health(&collect(&n, &xs(&XS)), &HealthLimits::default()).is_empty());
}

#[test]
fn health_reports_a_cancellation_and_its_rounding_error() {
    let n = parse("x * x - y * y");
    let batch = Batch::new([("x", vec![1.0 + 1e-8]), ("y", vec![1.0])]).unwrap();
    let stats = collect(&n, &batch);
    let warnings = health(&stats, &HealthLimits::default());
    assert_eq!(warnings.len(), 2);
    assert!(warnings.iter().all(|w| w.id == stats.index().root()));
    assert!(matches!(warnings[0].kind, WarningKind::Cancellation(r) if r < 1e-6));
    assert!(matches!(warnings[1].kind, WarningKind::RoundingError(e) if e > 1e-9));
}

#[test]
fn health_reports_each_error_at_its_origin() {
    let n = parse("sqrt(x) + 1 / x");
    let stats = collect(&n, &xs(&[-1.0, 0.0, 4.0]));
    let kinds: Vec<_> = health(&stats, &HealthLimits::default())
        .into_iter()
        .map(|w| (w.id, w.kind))
        .collect();
    assert_eq!(
        kinds,
        vec![
            (
                stats.index().id_at([0]).unwrap(),
                WarningKind::Errors(ErrorKind::NoRealValue, 1)
            ),
            (
                stats.index().id_at([1]).unwrap(),
                WarningKind::Errors(ErrorKind::DivByZero, 1)
            ),
        ]
    );
}

#[test]
fn health_uses_the_given_limits() {
    let n = parse("x - 1");
    let stats = collect(&n, &xs(&[1.25]));
    let strict = HealthLimits {
        min_cancellation_ratio: 0.5,
        ..HealthLimits::default()
    };
    assert!(health(&stats, &HealthLimits::default()).is_empty());
    assert_eq!(health(&stats, &strict).len(), 1);
}

#[test]
fn select_form_prefers_the_form_with_fewer_errors() {
    // The two forms are equal where x is not zero.
    let forms = vec![parse("x * x / x"), parse("x")];
    let (best, score) = select_form(forms, &xs(&[0.0, 1.0, 2.0])).unwrap();
    assert_eq!(best, parse("x"));
    assert_eq!(score.errors, 0);
}

#[test]
fn select_form_returns_the_first_of_equal_forms() {
    let forms = vec![parse("x + 1"), parse("1 + x")];
    assert_eq!(select_form(forms, &xs(&XS)).unwrap().0, parse("x + 1"));
}

#[test]
fn select_form_of_no_candidates_is_none() {
    assert!(select_form(Vec::new(), &xs(&XS)).is_none());
}

#[test]
fn log_space_candidates_are_positive_scales_of_wide_positive_values() {
    let wide = xs(&[0.01, 1.0, 100.0]);
    let candidates = |expr: &str, batch: &Batch| {
        let n = parse(expr);
        let stats = collect(&n, batch);
        log_space_candidates(&n, &stats)
            .unwrap()
            .into_iter()
            .map(|id| stats.index().node(&n, id).unwrap().to_string())
            .collect::<Vec<_>>()
    };
    assert_eq!(candidates("3 * x + 7", &wide), vec!["3"]);
    assert_eq!(candidates("x / 4", &wide), vec!["4"]);
    // A negative constant is not a candidate.
    assert!(candidates("(0 - 3) * x", &wide).is_empty());
    // The values of x do not cover a factor of 100.
    assert!(candidates("3 * x", &xs(&[1.0, 2.0, 50.0])).is_empty());
    // The values of x are not all positive.
    assert!(candidates("3 * x", &xs(&[-1.0, 0.01, 100.0])).is_empty());
}

#[test]
fn log_space_candidates_improve_the_fit_of_a_scale() {
    let n = parse("3 * x");
    let batch = xs_with(&[0.01, 1.0, 100.0], |x| 2000.0 * x);
    let stats = collect(&n, &batch);
    let options = FitOptions {
        parameters: Parameters::with_log_scale(&n, &log_space_candidates(&n, &stats).unwrap()),
        ..FitOptions::default()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
    assert!(report.final_loss < 1e-12 * report.initial_loss);
}

#[test]
fn resample_weights_have_a_mean_of_one() {
    let n = parse("{x if x < 0; otherwise 2 * x}");
    let weights = resample_weights(&BatchTrace::collect(&n, &xs_with(&XS, |x| x * x)), 1.0);
    assert_eq!(weights.len(), XS.len());
    assert!((weights.iter().sum::<f64>() / XS.len() as f64 - 1.0).abs() < 1e-12);
    assert!(weights.iter().all(|w| *w >= 0.0));
}

#[test]
fn resample_weights_grow_near_a_boundary() {
    // The batch has no targets, so only the margin gives weight.
    let n = parse("{x if x < 0; otherwise 2 * x}");
    let weights = resample_weights(
        &BatchTrace::collect(&n, &xs(&[-10.0, -0.1, 0.1, 10.0])),
        1.0,
    );
    assert!(weights[1] > 5.0 * weights[0]);
    assert!(weights[2] > 5.0 * weights[3]);
    assert_eq!(weights[1], weights[2]);
}

#[test]
fn resample_weights_without_a_boundary_weight_use_only_the_residual() {
    let n = parse("{x if x < 0; otherwise 2 * x}");
    let batch = xs_with(&[-1.0, 1.0, 2.0], |x| if x < 0.0 { x } else { 3.0 * x });
    assert_eq!(
        resample_weights(&BatchTrace::collect(&n, &batch), 0.0),
        vec![0.0, 1.0, 2.0]
    );
}

#[test]
fn resample_weights_are_uniform_when_no_sample_has_information() {
    let n = parse("2 * x");
    assert_eq!(
        resample_weights(&BatchTrace::collect(&n, &xs(&[1.0, 2.0])), 1.0),
        vec![1.0, 1.0]
    );
}

#[test]
fn resampled_batch_holds_more_of_the_samples_with_a_large_error() {
    let n = parse("x");
    let batch = xs_with(&[1.0, 2.0, 3.0, 4.0], |x| if x > 3.5 { x + 8.0 } else { x });
    let weights = resample_weights(&BatchTrace::collect(&n, &batch), 1.0);
    let drawn = batch.resample(&weights, 4).unwrap();
    assert_eq!(drawn.column("x"), Some(&[4.0, 4.0, 4.0, 4.0][..]));
}

#[test]
fn statistics_drive_an_expression_to_the_target() {
    // The target is a piecewise function. The start has the right
    // structure, the wrong constants, the wrong threshold, and a branch
    // that the batch does not use.
    let target = |x: f64| {
        if x < 1.5 {
            3.0 * x - 1.0
        } else {
            0.5 * x + 4.0
        }
    };
    let xs_values: Vec<f64> = (-8..=12).map(|i| f64::from(i) * 0.5).collect();
    let batch = xs_with(&xs_values, target);
    let start = parse("{0 if x > 1000; 1 * x + 0 if x < 0; otherwise 1 * x + 0}");
    let initial_loss = mean_loss(&start, &batch);

    // Remove the branch that no sample selects.
    let n = pruned(&start, &batch);
    assert_eq!(n, parse("{1 * x + 0 if x < 0; otherwise 1 * x + 0}"));

    // Fit the constants, move the threshold, and fit again.
    let n = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default())
        .unwrap()
        .expr;
    let fitted_loss = mean_loss(&n, &batch);
    assert!(fitted_loss < initial_loss);
    let n = (0..4).fold(n, |n, _| {
        let moved = tune_thresholds(&BatchTrace::collect(&n, &batch), Loss::SquaredError)
            .unwrap()
            .first()
            .and_then(|proposal| proposal.apply(&n))
            .unwrap_or(n);
        fit_constants(&BatchTrace::collect(&moved, &batch), &FitOptions::default())
            .unwrap()
            .expr
    });
    let final_loss = mean_loss(&n, &batch);
    assert!(final_loss < 1e-12, "{final_loss}");

    // The result has no numerical problems and nothing to prune.
    let stats = collect(&n, &batch);
    assert!(health(&stats, &HealthLimits::default()).is_empty());
    assert!(
        prune(&n, &stats, &PruneOptions::default())
            .unwrap()
            .is_empty()
    );
    assert!(affine_corrections(&n, &stats, 1e-9).unwrap().is_empty());
}

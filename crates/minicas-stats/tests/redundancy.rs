//! The redundant directions of the parameters of an expression, and the
//! fit that selects one set of constants.

use minicas_core::EnumTy;
use minicas_core::ast::{Node, NodeId, NodeIndex};
use minicas_stats::{
    Batch, BatchTrace, FitError, FitOptions, FitReport, Gauge, Method, Parameter, Parameters,
    Program, RedundancyOptions, RedundantDirection, Scale, fit_constants, redundant_directions,
};

fn parse(text: &str) -> Node {
    text.parse().unwrap()
}

fn id_at(n: &Node, path: &[usize]) -> NodeId {
    NodeIndex::new(n).id_at(path.iter().copied()).unwrap()
}

/// Returns a batch with the rational variable `x` and the selectors `a`
/// and `b`. Each sample is a value of `x`, the position of the variant of
/// `a` in `{Yes, No, Maybe}` and the position of the variant of `b` in
/// `{On, Off}`.
fn batch(samples: &[(f64, usize, usize)]) -> Batch {
    let a = EnumTy::new(["Yes", "No", "Maybe"]).unwrap();
    let b = EnumTy::new(["On", "Off"]).unwrap();
    Batch::new([("x", samples.iter().map(|s| s.0).collect::<Vec<_>>())])
        .unwrap()
        .with_categories(
            "a",
            a.clone(),
            samples.iter().map(|s| a.variant_at(s.1).unwrap()),
        )
        .unwrap()
        .with_categories(
            "b",
            b.clone(),
            samples.iter().map(|s| b.variant_at(s.2).unwrap()),
        )
        .unwrap()
}

/// A batch with each combination of the variants and three values of `x`.
fn full_batch() -> Batch {
    let samples: Vec<(f64, usize, usize)> = [1.0, 2.0, 3.0]
        .iter()
        .cycle()
        .zip(0..18usize)
        .map(|(x, i)| (*x, (i / 3) % 3, (i / 9) % 2))
        .collect();
    batch(&samples)
}

fn directions(n: &Node, batch: &Batch) -> Vec<RedundantDirection> {
    redundant_directions(
        &BatchTrace::collect(n, batch),
        &RedundancyOptions::default(),
    )
    .unwrap()
}

/// Returns the weight of the parameter at the path in the direction, or
/// zero if the direction does not have the parameter.
fn weight(n: &Node, direction: &RedundantDirection, path: &[usize]) -> f64 {
    let id = id_at(n, path);
    direction
        .weights
        .iter()
        .find(|(known, _)| *known == id)
        .map_or(0.0, |(_, w)| *w)
}

fn close(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-9
}

#[test]
fn embedding_plus_a_constant_has_one_direction() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] + 10");
    let found = directions(&n, &full_batch());
    assert_eq!(found.len(), 1);
    let d = &found[0];
    assert_eq!(d.weights.len(), 4);
    // Each entry has the same weight, and the constant has the opposite
    // weight.
    let entry = weight(&n, d, &[0, 0]);
    assert!(close(entry, 0.5), "{d:?}");
    assert!(close(weight(&n, d, &[0, 1]), entry));
    assert!(close(weight(&n, d, &[0, 2]), entry));
    assert!(close(weight(&n, d, &[1]), -entry));
    assert!(d.curvature < 1e-12);
}

#[test]
fn expression_with_one_set_of_constants_has_no_direction() {
    let batch = full_batch();
    for text in [
        "a[Yes: 1, No: 2, Maybe: 3] * x",
        "a[Yes: 1, No: 2, Maybe: 3] * x + 4",
        "2 * x + 1",
        "a[Yes: 1, No: 2, Maybe: 3] * x + b[On: 1, Off: 2]",
    ] {
        assert_eq!(directions(&parse(text), &batch), vec![], "{text}");
    }
}

#[test]
fn sum_of_two_embeddings_has_one_direction() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] + b[On: 4, Off: 5]");
    let found = directions(&n, &full_batch());
    assert_eq!(found.len(), 1);
    let d = &found[0];
    let (a, b) = (weight(&n, d, &[0, 0]), weight(&n, d, &[1, 0]));
    assert!(close(a, -b), "{d:?}");
    assert!(close(weight(&n, d, &[0, 2]), a));
    assert!(close(weight(&n, d, &[1, 1]), b));
}

#[test]
fn product_of_two_constants_has_one_direction() {
    let n = parse("2 * (3 * x)");
    let found = directions(&n, &full_batch());
    assert_eq!(found.len(), 1);
    // An increase of 2 by a fraction and a decrease of 3 by the same
    // fraction change no value: the weights are in the ratio 2 to -3.
    let (two, three) = (weight(&n, &found[0], &[0]), weight(&n, &found[0], &[1, 0]));
    assert!(close(two / three, -2.0 / 3.0), "{:?}", found[0]);
}

#[test]
fn product_of_two_embeddings_has_a_direction_for_the_scale() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] * b[On: 1, Off: 2] + x");
    let found = directions(&n, &full_batch());
    assert_eq!(found.len(), 1);
    // The entries of `a` change in proportion to their values, and the
    // entries of `b` in the opposite direction.
    let d = &found[0];
    assert!(close(
        weight(&n, d, &[0, 0, 1]) / weight(&n, d, &[0, 0, 0]),
        2.0
    ));
    assert!(close(
        weight(&n, d, &[0, 1, 0]) / weight(&n, d, &[0, 0, 0]),
        -1.0
    ));
}

#[test]
fn two_redundant_offsets_give_two_directions() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] + b[On: 4, Off: 5] + 6");
    assert_eq!(directions(&n, &full_batch()).len(), 2);
}

#[test]
fn entry_with_no_sample_is_not_a_part_of_a_direction() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] + 10");
    // No sample has the variant `Maybe`.
    let found = directions(&n, &batch(&[(1.0, 0, 0), (2.0, 1, 0), (3.0, 0, 1)]));
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].weights.len(), 3);
    assert_eq!(weight(&n, &found[0], &[0, 2]), 0.0);
}

#[test]
fn batch_can_make_a_direction_redundant() {
    // With one value of `x`, the two constants have the same effect.
    let n = parse("2 * x + 1");
    let found = directions(&n, &batch(&[(3.0, 0, 0), (3.0, 1, 1)]));
    assert_eq!(found.len(), 1);
    assert!(close(
        weight(&n, &found[0], &[1]) / weight(&n, &found[0], &[0, 0]),
        -3.0
    ));
}

#[test]
fn only_the_given_parameters_are_checked() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3] + 10");
    // The constant 10 is not a parameter, so the entries cannot change.
    let options = RedundancyOptions {
        parameters: Parameters::Only(
            [[0, 0], [0, 1], [0, 2]]
                .iter()
                .map(|path| Parameter::linear(id_at(&n, path)))
                .collect(),
        ),
        ..RedundancyOptions::default()
    };
    assert_eq!(
        redundant_directions(&BatchTrace::collect(&n, &full_batch()), &options),
        Ok(vec![])
    );
}

#[test]
fn larger_tolerance_reports_a_direction_with_a_small_effect() {
    // The two constants have almost the same effect, because `x` changes
    // by a small fraction.
    let n = parse("2 * x + 1");
    let batch = batch(&[(1000.0, 0, 0), (1001.0, 1, 1), (999.0, 2, 0)]);
    assert_eq!(directions(&n, &batch), vec![]);
    let options = RedundancyOptions {
        tolerance: 1e-5,
        ..RedundancyOptions::default()
    };
    let found = redundant_directions(&BatchTrace::collect(&n, &batch), &options).unwrap();
    assert_eq!(found.len(), 1);
    assert!(found[0].curvature > 1e-9 && found[0].curvature < 1e-5);
}

#[test]
fn errors_are_the_errors_of_the_fit() {
    let batch = full_batch();
    assert_eq!(
        redundant_directions(
            &BatchTrace::collect(&parse("x + y"), &batch),
            &RedundancyOptions::default()
        ),
        Err(FitError::NoParameters)
    );
    assert_eq!(
        redundant_directions(
            &BatchTrace::collect(&parse("2 * y"), &batch),
            &RedundancyOptions::default()
        ),
        Err(FitError::NoResiduals)
    );
}

/// Returns the batch of [full_batch] with the values of the expression as
/// the targets.
fn batch_with_targets_of(truth: &str) -> Batch {
    let batch = full_batch();
    let truth = parse(truth);
    let program = Program::new(&truth);
    let constants: Vec<f64> = program.constants(&truth).unwrap();
    let mut evaluator = program.evaluator::<f64>(&batch);
    let targets = (0..batch.sample_count())
        .map(|row| {
            evaluator
                .forward(row, &constants)
                .unwrap()
                .root()
                .real()
                .unwrap()
        })
        .collect();
    batch.with_targets(targets).unwrap()
}

fn minimum_norm() -> FitOptions {
    FitOptions {
        gauge: Gauge::MinimumNorm,
        ..FitOptions::default()
    }
}

/// Returns the value of each constant of the expression, in pre-order.
fn constants(n: &Node) -> Vec<f64> {
    Program::new(n).constants(n).unwrap()
}

fn assert_constants(report: &FitReport, expected: &[f64], tolerance: f64) {
    let got = constants(&report.expr);
    assert_eq!(got.len(), expected.len());
    got.iter()
        .zip(expected)
        .for_each(|(g, e)| assert!((g - e).abs() < tolerance, "{got:?} is not {expected:?}"));
}

#[test]
fn minimum_norm_gives_the_entries_a_mean_of_zero() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + 0");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert!(report.final_loss < 1e-20, "{}", report.final_loss);
    assert_constants(&report, &[-2.0, -1.0, 3.0, 13.0], 1e-9);
    assert_eq!(report.redundant.len(), 1);
    assert_eq!(report.redundant[0].weights.len(), 4);
}

#[test]
fn minimum_norm_does_not_depend_on_the_start() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let starts = [
        "a[Yes: 0, No: 0, Maybe: 0] + 0",
        "a[Yes: 50, No: 3, Maybe: 8] + 100",
    ];
    let fit = |options: &FitOptions| {
        starts.map(|start| {
            constants(
                &fit_constants(&BatchTrace::collect(&parse(start), &batch), options)
                    .unwrap()
                    .expr,
            )
        })
    };
    let [first, second] = fit(&minimum_norm());
    first
        .iter()
        .zip(&second)
        .for_each(|(a, b)| assert!(close(*a, *b), "{first:?} and {second:?}"));
    // Without the option, the start selects the constants.
    let [first, second] = fit(&FitOptions::default());
    assert!(
        (first[3] - second[3]).abs() > 1.0,
        "{first:?} and {second:?}"
    );
}

#[test]
fn free_gauge_does_not_look_for_directions() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + 0");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
    assert_eq!(report.redundant, vec![]);
}

#[test]
fn minimum_norm_changes_nothing_with_one_set_of_constants() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] * x + 10");
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] * x + 0");
    let free = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
    let selected = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert_eq!(selected.expr, free.expr);
    assert_eq!(selected.iterations, free.iterations);
    assert_eq!(selected.redundant, vec![]);
}

#[test]
fn minimum_norm_moves_a_converged_expression() {
    // The start has the values of the targets, so the fit has no step.
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let n = parse("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert_constants(&report, &[-2.0, -1.0, 3.0, 13.0], 1e-9);
    assert!(report.final_loss < 1e-20, "{}", report.final_loss);
    assert!(report.iterations > 0);
}

#[test]
fn minimum_norm_selects_the_offsets_of_two_embeddings() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + b[On: 4, Off: 8] + 1");
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + b[On: 0, Off: 0] + 0");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert!(report.final_loss < 1e-20, "{}", report.final_loss);
    // Each embedding has a mean of zero, and the constant has the rest.
    assert_constants(&report, &[-2.0, -1.0, 3.0, -2.0, 2.0, 10.0], 1e-9);
    assert_eq!(report.redundant.len(), 2);
}

#[test]
fn minimum_norm_keeps_an_entry_with_no_sample() {
    let truth = parse("a[Yes: 1, No: 5, Maybe: 0] + 10");
    let samples = [(1.0, 0, 0), (2.0, 1, 0), (3.0, 0, 1), (4.0, 1, 1)];
    let targets = samples
        .iter()
        .map(|s| constants(&truth)[s.1] + 10.0)
        .collect();
    let batch = batch(&samples).with_targets(targets).unwrap();
    let n = parse("a[Yes: 0, No: 0, Maybe: 77] + 0");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    // The two entries with samples have a mean of zero.
    assert_constants(&report, &[-2.0, 2.0, 77.0, 13.0], 1e-9);
    assert_eq!(report.unidentified, vec![id_at(&n, &[0, 2])]);
}

#[test]
fn minimum_norm_balances_a_product_of_two_constants() {
    // The direction is redundant only to first order, so each move is
    // followed by steps of the fit.
    let batch = batch_with_targets_of("12 * x");
    let n = parse("1 * (2 * x)");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert!(report.final_loss < 1e-16, "{}", report.final_loss);
    let got = constants(&report.expr);
    assert!((got[0] * got[1] - 12.0).abs() < 1e-7, "{got:?}");
    assert!((got[0] - got[1]).abs() < 1e-3, "{got:?}");
}

#[test]
fn minimum_norm_works_with_each_method_precision_and_scale() {
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + 1");
    let single = BatchTrace::<f32>::collect_as(&n, &batch);
    let report = fit_constants(&single, &minimum_norm()).unwrap();
    assert_constants(&report, &[-2.0, -1.0, 3.0, 13.0], 1e-3);

    let descent = FitOptions {
        method: Method::GradientDescent { rate: 0.5 },
        max_iterations: 2000,
        ..minimum_norm()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &descent).unwrap();
    assert_constants(&report, &[-2.0, -1.0, 3.0, 13.0], 1e-4);

    // The offset is a logarithmic parameter. The entries still get a mean
    // of zero, because only the entries are in the sum of the squares.
    let log = FitOptions {
        parameters: Parameters::Only(
            [[0, 0].as_slice(), &[0, 1], &[0, 2]]
                .iter()
                .map(|path| Parameter::linear(id_at(&n, path)))
                .chain([Parameter {
                    id: id_at(&n, &[1]),
                    scale: Scale::Log,
                }])
                .collect(),
        ),
        ..minimum_norm()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &log).unwrap();
    assert!(report.final_loss < 1e-12, "{}", report.final_loss);
    assert_constants(&report, &[-2.0, -1.0, 3.0, 13.0], 1e-4);
}

#[test]
fn minimum_norm_does_not_increase_the_loss_of_a_fit_with_residuals() {
    // The targets are not the values of any set of constants.
    let batch = full_batch();
    let targets = (0..batch.sample_count())
        .map(|row| [3.0, -1.0, 4.0, 1.0, -5.0, 9.0, 2.0][row % 7])
        .collect();
    let batch = batch.with_targets(targets).unwrap();
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + b[On: 0, Off: 0] * x + 0");
    let free = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
    let selected = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    assert!(selected.final_loss <= free.final_loss * (1.0 + 1e-9));
    let got = constants(&selected.expr);
    // The last steps of the fit change the entries by a small amount.
    assert!((got[0] + got[1] + got[2]).abs() < 1e-6, "{got:?}");
}

#[test]
fn negative_entry_in_the_text_is_an_entry() {
    // The text `-3` is the negation of the constant 3.
    let batch = batch_with_targets_of("a[Yes: 1, No: 2, Maybe: 6] + 10");
    let n = parse("a[Yes: 50, No: -3, Maybe: 8] + 100");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &minimum_norm()).unwrap();
    // The second constant is the operand of the negation, so the entry
    // for `No` is -1.
    assert_constants(&report, &[-2.0, 1.0, 3.0, 13.0], 1e-9);
}

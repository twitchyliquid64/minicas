//! The redundant directions of the parameters of an expression, and the
//! fit that selects one set of constants.

use minicas_core::EnumTy;
use minicas_core::ast::{Node, NodeId, NodeIndex};
use minicas_stats::{
    Batch, FitError, Parameter, Parameters, RedundancyOptions, RedundantDirection,
    redundant_directions,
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
    redundant_directions(n, batch, &RedundancyOptions::default()).unwrap()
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
        redundant_directions(&n, &full_batch(), &options),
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
    let found = redundant_directions(&n, &batch, &options).unwrap();
    assert_eq!(found.len(), 1);
    assert!(found[0].curvature > 1e-9 && found[0].curvature < 1e-5);
}

#[test]
fn errors_are_the_errors_of_the_fit() {
    let batch = full_batch();
    assert_eq!(
        redundant_directions(&parse("x + y"), &batch, &RedundancyOptions::default()),
        Err(FitError::NoParameters)
    );
    assert_eq!(
        redundant_directions(&parse("2 * y"), &batch, &RedundancyOptions::default()),
        Err(FitError::NoResiduals)
    );
}

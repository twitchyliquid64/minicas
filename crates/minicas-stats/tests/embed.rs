//! An expression with an embedding: the evaluation, the statistics and the
//! fit of its entries.

use minicas_core::EnumTy;
use minicas_core::ast::{Node, NodeId, NodeIndex};
use minicas_stats::{
    Batch, BatchTrace, ErrorKind, ExprStats, FitOptions, Loss, Method, NodeValue, Program,
    PruneOptions, fit_constants, fittable_constants, prune,
};

fn answer() -> EnumTy {
    EnumTy::new(["Yes", "No", "Maybe"]).unwrap()
}

fn parse(text: &str) -> Node {
    text.parse().unwrap()
}

/// Returns a batch with the rational variable `x` and the selector `a`.
/// Each sample is a value of `x`, the name of the variant of `a` and the
/// target.
fn batch(samples: &[(f64, &str, f64)]) -> Batch {
    let ty = answer();
    Batch::new([("x", samples.iter().map(|s| s.0).collect::<Vec<_>>())])
        .unwrap()
        .with_categories(
            "a",
            ty.clone(),
            samples.iter().map(|s| ty.variant(s.1).unwrap()),
        )
        .unwrap()
        .with_targets(samples.iter().map(|s| s.2).collect())
        .unwrap()
}

fn id_at(n: &Node, path: &[usize]) -> NodeId {
    NodeIndex::new(n).id_at(path.iter().copied()).unwrap()
}

/// Returns the root of the expression for each sample, from the float
/// evaluator.
fn roots(n: &Node, batch: &Batch) -> Vec<NodeValue<f64>> {
    let program = Program::new(n);
    let constants: Vec<f64> = program.constants(n).unwrap();
    let mut evaluator = program.evaluator::<f64>(batch);
    (0..evaluator.sample_count())
        .map(|row| evaluator.forward(row, &constants).unwrap().root())
        .collect()
}

#[test]
fn fit_learns_one_entry_for_each_variant() {
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] * x + 0");
    let samples: Vec<(f64, &str, f64)> = (1..=12)
        .map(|i| {
            let x = f64::from(i);
            match i % 3 {
                0 => (x, "Yes", 2.0 * x + 1.0),
                1 => (x, "No", 5.0 * x + 1.0),
                _ => (x, "Maybe", 0.5 * x + 1.0),
            }
        })
        .collect();
    let report = fit_constants(
        &BatchTrace::collect(&n, &batch(&samples)),
        &FitOptions::default(),
    )
    .unwrap();
    assert!(report.final_loss < 1e-18, "{}", report.final_loss);
    // The fitted constants are floats, so compare with a tolerance.
    let program = Program::new(&report.expr);
    let constants: Vec<f64> = program.constants(&report.expr).unwrap();
    [2.0, 5.0, 0.5, 1.0]
        .iter()
        .zip(&constants)
        .for_each(|(expected, got)| assert!((expected - got).abs() < 1e-9, "{constants:?}"));
    assert_eq!(report.unidentified, vec![]);
}

#[test]
fn entry_for_a_variant_with_no_sample_stays_unchanged() {
    let n = parse("a[Yes: 0, No: 0, Maybe: 7] * x");
    let samples = [(1.0, "Yes", 2.0), (2.0, "No", 6.0), (3.0, "Yes", 6.0)];
    let report = fit_constants(
        &BatchTrace::collect(&n, &batch(&samples)),
        &FitOptions::default(),
    )
    .unwrap();
    assert_eq!(report.expr, parse("a[Yes: 2, No: 3, Maybe: 7] * x"));
    assert_eq!(report.unidentified, vec![id_at(&n, &[0, 2])]);
}

#[test]
fn each_method_and_precision_fits_the_entries() {
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + x");
    let samples = [
        (1.0, "Yes", 2.0),
        (2.0, "No", 5.0),
        (3.0, "Maybe", 2.0),
        (4.0, "Yes", 5.0),
    ];
    let batch = batch(&samples);
    let single = fit_constants(
        &BatchTrace::<f32>::collect_as(&n, &batch),
        &FitOptions::default(),
    )
    .unwrap();
    assert!(single.final_loss < 1e-10, "{}", single.final_loss);
    let options = [
        FitOptions::default(),
        FitOptions {
            method: Method::GradientDescent { rate: 1.0 },
            max_iterations: 500,
            ..FitOptions::default()
        },
    ];
    for options in options {
        let report = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
        assert!(
            report.final_loss < 1e-10,
            "{options:?}: {}",
            report.final_loss
        );
    }
}

#[test]
fn fit_converges_with_a_redundant_offset() {
    // A change of the offset and the opposite change of each entry give
    // the same values, so the constants are not unique.
    let n = parse("a[Yes: 0, No: 0, Maybe: 0] + 0");
    let samples = [(0.0, "Yes", 1.0), (0.0, "No", 2.0), (0.0, "Maybe", 4.0)];
    let report = fit_constants(
        &BatchTrace::collect(&n, &batch(&samples)),
        &FitOptions::default(),
    )
    .unwrap();
    assert!(report.final_loss < 1e-12, "{}", report.final_loss);
}

#[test]
fn entries_are_fittable_constants() {
    let n = parse("a[Yes: 1, No: pow(x, 2), Maybe: 3 * x]");
    assert_eq!(
        fittable_constants(&n),
        vec![id_at(&n, &[0]), id_at(&n, &[2, 0])]
    );
}

#[test]
fn float_evaluation_agrees_with_the_exact_evaluation() {
    let n = parse("a[Yes: 2 * x, No: 1 / (x - 2), Maybe: -x] + 1");
    let samples = [
        (1.5, "Yes", 0.0),
        (2.0, "No", 0.0),
        (4.0, "No", 0.0),
        (3.0, "Maybe", 0.0),
    ];
    let batch = batch(&samples);
    assert_eq!(
        roots(&n, &batch),
        vec![
            NodeValue::Real(4.0),
            NodeValue::Error {
                kind: ErrorKind::DivByZero,
                origin: false
            },
            NodeValue::Real(1.5),
            NodeValue::Real(-2.0),
        ]
    );
    let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
    let root = stats.node(stats.index().root()).unwrap();
    assert_eq!(root.reached(), 4);
    assert_eq!(root.values().count(), 3);
    assert_eq!(root.values().max(), Some(4.0));
}

#[test]
fn a_sample_reaches_only_its_entry() {
    let n = parse("a[Yes: 2 * x, No: 5, Maybe: x] * 3");
    let batch = batch(&[(4.0, "Yes", 0.0), (4.0, "No", 0.0)]);
    let program = Program::new(&n);
    let constants: Vec<f64> = program.constants(&n).unwrap();
    let mut evaluator = program.evaluator::<f64>(&batch);
    let (two, five, embed) = (id_at(&n, &[0, 0, 0]), id_at(&n, &[0, 1]), id_at(&n, &[0]));

    let backward = evaluator.forward(0, &constants).unwrap().backward();
    assert_eq!(backward.value(embed), Some(NodeValue::Real(8.0)));
    assert_eq!(backward.sensitivity(two), Some(12.0));
    assert_eq!(backward.value(five), Some(NodeValue::NotReached));
    assert_eq!(backward.sensitivity(five), None);
    assert_eq!(backward.reached().count(), 6);

    // The results of the first sample do not stay for the second sample.
    let backward = evaluator.forward(1, &constants).unwrap().backward();
    assert_eq!(backward.value(embed), Some(NodeValue::Real(5.0)));
    assert_eq!(backward.sensitivity(five), Some(3.0));
    assert_eq!(backward.value(two), Some(NodeValue::NotReached));
    assert_eq!(backward.sensitivity(two), None);
    assert_eq!(
        backward.reached().collect::<Vec<_>>(),
        vec![program.index().root(), embed, five, id_at(&n, &[1])]
    );
}

#[test]
fn selector_needs_a_column_of_its_enumeration_type() {
    let n = parse("a[Yes: 1, No: 2, Maybe: 3]");
    let error = |kind| NodeValue::Error { kind, origin: true };

    let missing = Batch::new([("x", vec![1.0])]).unwrap();
    assert_eq!(roots(&n, &missing), vec![error(ErrorKind::UnknownIdent)]);

    let rational = Batch::new([("a", vec![1.0])]).unwrap();
    assert_eq!(roots(&n, &rational), vec![error(ErrorKind::UnexpectedType)]);

    // The same names in a different order are a different type.
    let other = EnumTy::new(["No", "Yes", "Maybe"]).unwrap();
    let wrong = Batch::new(Vec::<(String, Vec<f64>)>::new())
        .unwrap()
        .with_categories("a", other.clone(), other.variant("Yes"))
        .unwrap();
    assert_eq!(roots(&n, &wrong), vec![error(ErrorKind::UnexpectedType)]);

    // The statistics have the same kinds of errors.
    for (batch, kind) in [
        (&missing, ErrorKind::UnknownIdent),
        (&rational, ErrorKind::UnexpectedType),
        (&wrong, ErrorKind::UnexpectedType),
    ] {
        let stats = ExprStats::collect(&n, batch, Loss::SquaredError);
        let root = stats.node(stats.index().root()).unwrap();
        assert_eq!(root.errors().collect::<Vec<_>>(), vec![(kind, 1)]);
    }
}

#[test]
fn statistics_count_the_samples_of_each_entry() {
    let n = parse("a[Yes: x, No: 2 * x, Maybe: 0]");
    let samples = [
        (1.0, "No", 2.0),
        (2.0, "No", 4.0),
        (3.0, "Yes", 3.0),
        (4.0, "No", 8.0),
    ];
    let stats = ExprStats::collect(&n, &batch(&samples), Loss::SquaredError);
    let root = stats.node(stats.index().root()).unwrap();
    assert_eq!(root.selection(), &[1, 3, 0]);
    let reached: Vec<u64> = [[0].as_slice(), &[1], &[2]]
        .iter()
        .map(|path| stats.node(id_at(&n, path)).unwrap().reached())
        .collect();
    assert_eq!(reached, vec![1, 3, 0]);
}

#[test]
fn prune_keeps_an_embedding() {
    // Each sample has the variant `Yes`, so the embedding has one value.
    let n = parse("a[Yes: 4, No: x, Maybe: 1 + 1] + x");
    let samples = [(1.0, "Yes", 0.0), (2.0, "Yes", 0.0)];
    let stats = ExprStats::collect(&n, &batch(&samples), Loss::SquaredError);
    assert_eq!(prune(&n, &stats, &PruneOptions::default()).unwrap(), vec![]);
}

#[test]
fn program_describes_only_the_same_enumeration_type() {
    let n = parse("a[Yes: 1, No: 2] * x");
    let program = Program::new(&n);
    assert_eq!(program.variables().collect::<Vec<_>>(), vec!["a", "x"]);
    assert!(program.describes(&parse("a[Yes: 5, No: 7] * x")));
    assert!(!program.describes(&parse("a[On: 1, Off: 2] * x")));
    assert!(!program.describes(&parse("b[Yes: 1, No: 2] * x")));
    assert_eq!(
        program.with_constants(&n, &[0.5, 4.0]),
        Ok(parse("a[Yes: 0.5, No: 4] * x"))
    );
}

#[test]
fn resample_keeps_the_variant_with_its_sample() {
    let batch = batch(&[(1.0, "Yes", 10.0), (2.0, "Maybe", 20.0)]);
    let drawn = batch.resample(&[1.0, 2.0], 3).unwrap();
    let names: Vec<String> = drawn
        .categories("a")
        .unwrap()
        .map(|v| v.to_string())
        .collect();
    assert_eq!(names, vec!["Yes", "Maybe", "Maybe"]);
    assert_eq!(drawn.column("x"), Some(&[1.0, 2.0, 2.0][..]));
}

#[test]
fn column_of_variants_must_have_one_type_and_one_value_for_each_sample() {
    use minicas_stats::BatchError;
    let (ty, other) = (answer(), EnumTy::new(["Yes"]).unwrap());
    let base = || Batch::new([("x", vec![1.0, 2.0])]).unwrap();
    assert!(matches!(
        base().with_categories("a", ty.clone(), other.variants()),
        Err(BatchError::WrongEnum { name, .. }) if name == "a"
    ));
    assert!(matches!(
        base().with_categories("a", ty.clone(), ty.variants()),
        Err(BatchError::LengthMismatch {
            expected: 2,
            found: 3,
            ..
        })
    ));
    assert_eq!(
        base().with_categories("x", ty.clone(), ty.variants().take(2)),
        Err(BatchError::DuplicateColumn("x".to_string()))
    );
}

//! Tests of the search for a dependence on a different variable or
//! subexpression.

use minicas_core::EnumTy;
use minicas_core::ast::{Node, NodeId};
use minicas_stats::{
    Batch, Dependence, DependenceError, DependenceForm, DependenceOptions, ExprStats, Loss,
    Program, Regressor, Regressors, Targets, dependences,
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

/// Returns a batch with the columns `x`, `y` and `z`, and the targets that
/// the function gives for each sample.
fn batch(count: usize, target: impl Fn(f64, f64, f64) -> f64) -> Batch {
    let (x, y, z) = (
        column(1, count, -2.0, 2.0),
        column(2, count, -1.0, 3.0),
        column(3, count, 0.5, 4.0),
    );
    let targets = x
        .iter()
        .zip(&y)
        .zip(&z)
        .map(|((x, y), z)| target(*x, *y, *z))
        .collect();
    Batch::new([("x", x), ("y", y), ("z", z)])
        .unwrap()
        .with_targets(targets)
        .unwrap()
}

fn id(n: &Node, path: &[usize]) -> NodeId {
    ExprStats::collect(n, &Batch::new([("x", vec![])]).unwrap(), Loss::SquaredError)
        .index()
        .id_at(path.iter().copied())
        .unwrap()
}

fn mean_loss(n: &Node, batch: &Batch) -> f64 {
    ExprStats::collect(n, batch, Loss::SquaredError)
        .mean_loss()
        .unwrap()
}

fn variable(name: &str) -> Regressor {
    Regressor::Variable(name.to_string())
}

fn find(n: &Node, batch: &Batch) -> Vec<Dependence> {
    dependences(n, batch, &DependenceOptions::default()).unwrap()
}

#[test]
fn a_different_variable_replaces_an_operand() {
    let n = parse("x * z + 1");
    let batch = batch(200, |_, y, z| y * z + 1.0);
    let found = find(&n, &batch);
    let best = &found[0];
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (id(&n, &[0, 0]), &variable("y"), DependenceForm::Replace)
    );
    // The root is a linear function of the operand, so the prediction is
    // exact.
    let before = mean_loss(&n, &batch);
    assert!((best.predicted_gain - before).abs() < 1e-9 * before);
    let after = mean_loss(&best.proposal.apply(&n).unwrap(), &batch);
    assert!(after < 1e-18 * before, "{after}");
    assert_eq!(best.proposal.gain(), Some(best.predicted_gain));
}

#[test]
fn a_constant_gets_a_dependence_on_a_variable() {
    let n = parse("3 * x");
    let batch = batch(200, |x, y, _| (3.0 + 2.0 * y) * x);
    let found = find(&n, &batch);
    let best = &found[0];
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (id(&n, &[0]), &variable("y"), DependenceForm::Add)
    );
    let after = mean_loss(&best.proposal.apply(&n).unwrap(), &batch);
    assert!(after < 1e-18, "{after}");
}

#[test]
fn a_column_of_variants_gives_an_embedding() {
    let n = parse("2 * x + 1");
    let ty = EnumTy::new(["A", "B", "C"]).unwrap();
    let offsets = [1.0, 5.0, -2.0];
    let x = column(1, 90, -2.0, 2.0);
    let targets = x
        .iter()
        .enumerate()
        .map(|(i, x)| 2.0 * x + offsets[i % 3])
        .collect();
    let batch = Batch::new([("x", x)])
        .unwrap()
        .with_categories(
            "s",
            ty.clone(),
            (0..90).map(|i| ty.variant_at(i % 3).unwrap()),
        )
        .unwrap()
        .with_targets(targets)
        .unwrap();
    let found = find(&n, &batch);
    let best = &found[0];
    assert_eq!(
        (&best.regressor, best.form),
        (
            &Regressor::Categories("s".to_string()),
            DependenceForm::Entries
        )
    );
    // The baseline is the best offset, which removes only the mean of the
    // offsets.
    assert!(best.baseline_gain > 0.0 && best.baseline_gain < best.predicted_gain);
    let after = mean_loss(&best.proposal.apply(&n).unwrap(), &batch);
    assert!(after < 1e-18, "{after}");
}

#[test]
fn a_constant_becomes_an_embedding() {
    let n = parse("3 * x");
    let ty = EnumTy::new(["A", "B"]).unwrap();
    let x = column(1, 60, 0.5, 2.0);
    let targets = x
        .iter()
        .enumerate()
        .map(|(i, x)| [2.0, 7.0][i % 2] * x)
        .collect();
    let batch = Batch::new([("x", x)])
        .unwrap()
        .with_categories(
            "s",
            ty.clone(),
            (0..60).map(|i| ty.variant_at(i % 2).unwrap()),
        )
        .unwrap()
        .with_targets(targets)
        .unwrap();
    let options = DependenceOptions {
        targets: Targets::Only(vec![id(&n, &[0])]),
        ..DependenceOptions::default()
    };
    let found = dependences(&n, &batch, &options).unwrap();
    let after = found[0].proposal.apply(&n).unwrap();
    assert!(matches!(after.get([0]), Some(Node::Embed(_))), "{after}");
    assert!(mean_loss(&after, &batch) < 1e-18);
}

#[test]
fn a_subexpression_is_a_regressor() {
    // The target is 2 * pow(x, 2).
    let n = parse("pow(x, 2) + y");
    let batch = batch(200, |x, _, _| 2.0 * x * x);
    let square = id(&n, &[0]);
    let options = DependenceOptions {
        regressors: Regressors::Only(vec![Regressor::Subexpression(square)]),
        ..DependenceOptions::default()
    };
    let found = dependences(&n, &batch, &options).unwrap();
    let best = found
        .iter()
        .find(|d| (d.id, d.form) == (id(&n, &[1]), DependenceForm::Replace))
        .unwrap();
    assert!(mean_loss(&best.proposal.apply(&n).unwrap(), &batch) < 1e-18);
    // The regressor gets no score for the subexpression that it is.
    assert!(found.iter().all(|d| d.id != square));
}

#[test]
fn a_fit_with_no_error_has_no_dependence() {
    let n = parse("x * z + 1");
    assert_eq!(find(&n, &batch(100, |x, _, z| x * z + 1.0)), vec![]);
}

#[test]
fn a_regressor_with_no_relation_has_a_small_advantage() {
    // The error needs `y`. `z` has no relation to it.
    let n = parse("2 * x");
    let found = find(&n, &batch(1000, |x, y, _| 2.0 * x + y));
    let advantage = |name: &str| {
        found
            .iter()
            .filter(|d| d.regressor == variable(name))
            .map(Dependence::advantage)
            .fold(0.0, f64::max)
    };
    assert!(advantage("z") < 0.02 * advantage("y"));
}

#[test]
fn an_added_term_gets_one_score_for_equal_effects() {
    // A term that is added to `3 * x`, to `x` or to `1` has the effect of
    // a term that is added to the root.
    let n = parse("3 * x + 1");
    let found = find(&n, &batch(100, |x, y, _| 3.0 * x + 1.0 + y));
    let added: Vec<NodeId> = found
        .iter()
        .filter(|d| d.form == DependenceForm::Add && d.regressor == variable("y"))
        .map(|d| d.id)
        .collect();
    assert_eq!(added, vec![id(&n, &[]), id(&n, &[0, 0])]);
}

#[test]
fn the_score_uses_a_limited_number_of_samples() {
    let n = parse("x * z");
    let batch = batch(5000, |_, y, z| y * z);
    let options = DependenceOptions {
        max_samples: 100,
        ..DependenceOptions::default()
    };
    let found = dependences(&n, &batch, &options).unwrap();
    assert_eq!(found[0].samples, 100);
    assert_eq!(found[0].regressor, variable("y"));
}

#[test]
fn a_condition_gets_no_score() {
    let n = parse("{x if z < 2; otherwise 0}");
    let found = find(&n, &batch(200, |x, y, _| x + y));
    assert!(!found.is_empty());
    let in_condition = [parse("z"), parse("2"), parse("z < 2")];
    found.iter().for_each(|d| {
        let target = n.get(d.proposal.path.iter()).unwrap();
        assert!(!in_condition.contains(target), "{target}");
    });
}

#[test]
fn invalid_options_are_errors() {
    let n = parse("2 * x");
    let with_targets = batch(10, |x, _, _| x);
    let run = |batch: &Batch, options: DependenceOptions| dependences(&n, batch, &options);
    let no_targets = Batch::new([("x", vec![1.0])]).unwrap();
    assert_eq!(
        run(&no_targets, DependenceOptions::default()),
        Err(DependenceError::NoTargets)
    );
    let only = |regressor| DependenceOptions {
        regressors: Regressors::Only(vec![regressor]),
        ..DependenceOptions::default()
    };
    assert_eq!(
        run(&with_targets, only(variable("w"))),
        Err(DependenceError::NoColumn {
            name: "w".to_string()
        })
    );
    assert_eq!(
        run(&with_targets, only(Regressor::Categories("x".to_string()))),
        Err(DependenceError::NoCategories {
            name: "x".to_string()
        })
    );
    let missing = id(&parse("x + y + z"), &[1]);
    assert_eq!(
        run(&with_targets, only(Regressor::Subexpression(missing))),
        Err(DependenceError::NoNode(missing))
    );
    let targets = DependenceOptions {
        targets: Targets::Only(vec![missing]),
        ..DependenceOptions::default()
    };
    assert_eq!(
        run(&with_targets, targets),
        Err(DependenceError::NoNode(missing))
    );
}

/// Returns the options for the given targets and regressors.
fn only(targets: &[NodeId], regressors: &[Regressor]) -> DependenceOptions {
    DependenceOptions {
        targets: Targets::Only(targets.to_vec()),
        regressors: Regressors::Only(regressors.to_vec()),
        ..DependenceOptions::default()
    }
}

/// Asserts that the proposal of the dependence removes the error of the
/// expression for the batch.
fn assert_removes_the_error(n: &Node, batch: &Batch, dependence: &Dependence) {
    let before = mean_loss(n, batch);
    let after = mean_loss(&dependence.proposal.apply(n).unwrap(), batch);
    assert!(before > 1e-3, "{before}");
    assert!(after < 1e-12 * before, "{after}");
}

#[test]
fn the_square_of_a_variable_is_the_best_of_the_given_regressors() {
    // The target is 3 * pow(x, 2) + pow(x, 2). The operand `y` must be
    // the square of `x`, which the expression has as a subexpression.
    let n = parse("3 * y + pow(x, 2)");
    let batch = batch(300, |x, _, _| 4.0 * x * x);
    let index = Program::new(&n).index().clone();
    let (operand, square) = (index.id_at([0, 1]).unwrap(), index.id_at([1]).unwrap());
    let regressors = [
        variable("x"),
        variable("z"),
        Regressor::Subexpression(square),
    ];
    let found = dependences(&n, &batch, &only(&[operand], &regressors)).unwrap();
    let best = &found[0];
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (
            operand,
            &Regressor::Subexpression(square),
            DependenceForm::Replace
        )
    );
    assert_removes_the_error(&n, &batch, best);
    // `x` has no linear relation to its square for a range with the
    // centre 0, so the variable is a much worse regressor.
    let gain_of_x = found
        .iter()
        .filter(|d| d.regressor == variable("x"))
        .map(|d| d.predicted_gain)
        .fold(0.0, f64::max);
    assert!(gain_of_x < 0.1 * best.predicted_gain);
}

#[test]
fn a_column_of_variants_is_the_best_of_the_columns() {
    // The coefficient of `x` is 2, 7 or -3. The variant of `s` selects
    // it. `y` and `z` have no relation to the coefficient.
    let n = parse("3 * x");
    let ty = EnumTy::new(["A", "B", "C"]).unwrap();
    let count = 300;
    let (x, y, z) = (
        column(1, count, 0.5, 2.0),
        column(2, count, -1.0, 3.0),
        column(3, count, 0.5, 4.0),
    );
    let targets = x
        .iter()
        .enumerate()
        .map(|(i, x)| [2.0, 7.0, -3.0][i % 3] * x)
        .collect();
    let batch = Batch::new([("x", x), ("y", y), ("z", z)])
        .unwrap()
        .with_categories(
            "s",
            ty.clone(),
            (0..count).map(|i| ty.variant_at(i % 3).unwrap()),
        )
        .unwrap()
        .with_targets(targets)
        .unwrap();
    // The default regressors are the columns of the batch.
    let found = find(&n, &batch);
    let best = &found[0];
    let coefficient = id(&n, &[0]);
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (
            coefficient,
            &Regressor::Categories("s".to_string()),
            DependenceForm::Entries
        )
    );
    assert_removes_the_error(&n, &batch, best);
    let after = best.proposal.apply(&n).unwrap();
    assert!(matches!(after.get([0]), Some(Node::Embed(_))), "{after}");
}

#[test]
fn a_variable_is_the_best_of_the_given_regressors() {
    // The target is 2.5 * x * y + 1, so the coefficient of `x` must
    // depend on `y`.
    let n = parse("2.5 * x + 1");
    let batch = batch(300, |x, y, _| 2.5 * x * y + 1.0);
    let coefficient = id(&n, &[0, 0]);
    let regressors = [variable("y"), variable("z")];
    let found = dependences(&n, &batch, &only(&[coefficient], &regressors)).unwrap();
    let best = &found[0];
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (coefficient, &variable("y"), DependenceForm::Add)
    );
    assert_removes_the_error(&n, &batch, best);
    // Each result is for the given target.
    assert!(found.iter().all(|d| d.id == coefficient));
}

/// Returns a batch with the columns `x`, `y` and `z`, and the column `s`
/// with three variants. The target of a sample is `target(k, x, y, z)`,
/// where `k` is the item of `factors` for the variant of the sample.
fn batch_with_factors(factors: [f64; 3], target: impl Fn(f64, f64, f64, f64) -> f64) -> Batch {
    let count = 300;
    let ty = EnumTy::new(["A", "B", "C"]).unwrap();
    let (x, y, z) = (
        column(1, count, 0.5, 2.0),
        column(2, count, -1.0, 3.0),
        column(3, count, 0.5, 4.0),
    );
    let targets = x
        .iter()
        .zip(&y)
        .zip(&z)
        .enumerate()
        .map(|(i, ((x, y), z))| target(factors[i % 3], *x, *y, *z))
        .collect();
    Batch::new([("x", x), ("y", y), ("z", z)])
        .unwrap()
        .with_categories(
            "s",
            ty.clone(),
            (0..count).map(|i| ty.variant_at(i % 3).unwrap()),
        )
        .unwrap()
        .with_targets(targets)
        .unwrap()
}

fn categories(name: &str) -> Regressor {
    Regressor::Categories(name.to_string())
}

#[test]
fn a_column_of_variants_gives_a_factor_for_a_subexpression() {
    // The variant of `s` selects the factor of the product. The product
    // has no constant, so an offset for each variant cannot give it.
    let n = parse("x * y + z");
    let batch = batch_with_factors([2.0, 0.5, -3.0], |k, x, y, z| k * x * y + z);
    let found = find(&n, &batch);
    let best = &found[0];
    let product = id(&n, &[0]);
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (product, &categories("s"), DependenceForm::Scale)
    );
    // The baseline is the best factor for all variants.
    assert!(best.baseline_gain < best.predicted_gain);
    assert_removes_the_error(&n, &batch, best);
    let after = best.proposal.apply(&n).unwrap();
    assert!(matches!(after.get([0, 1]), Some(Node::Embed(_))), "{after}");
}

#[test]
fn an_operand_of_a_product_gets_no_factor() {
    // A factor for `x` or for `y` is the same change as a factor for the
    // product.
    let n = parse("x * y + z");
    let batch = batch_with_factors([2.0, 0.5, -3.0], |k, x, y, z| k * x * y + z);
    let product = id(&n, &[0]);
    assert!(
        find(&n, &batch)
            .iter()
            .filter(|d| d.form == DependenceForm::Scale)
            .all(|d| d.id != id(&n, &[0, 0]) && d.id != id(&n, &[0, 1]))
    );
    // A given target gets a score for each form.
    let operand = id(&n, &[0, 0]);
    let found = dependences(&n, &batch, &only(&[operand], &[categories("s")])).unwrap();
    assert!(found.iter().any(|d| d.form == DependenceForm::Scale));
    assert!(found.iter().all(|d| d.id == operand && d.id != product));
}

#[test]
fn a_product_with_a_constant_gets_no_factor() {
    // An embedding in the place of the coefficient is the same change as
    // a factor for the product.
    let n = parse("3 * x * y + z");
    let batch = batch_with_factors([2.0, 0.5, -3.0], |k, x, y, z| k * x * y + z);
    let found = find(&n, &batch);
    assert_eq!(found[0].form, DependenceForm::Entries);
    assert_removes_the_error(&n, &batch, &found[0]);
    assert!(
        found
            .iter()
            .filter(|d| d.form == DependenceForm::Scale)
            .all(|d| d.id != id(&n, &[0]) && d.id != id(&n, &[0, 0]))
    );
}

#[test]
fn a_product_with_an_embedding_of_the_regressor_gets_no_second_factor() {
    let n = parse("x * y + z");
    let first = batch_with_factors([2.0, 0.5, -3.0], |k, x, y, z| k * x * y + z);
    let with_factor = find(&n, &first)[0].proposal.apply(&n).unwrap();
    // The factors of the second batch are different, so the embedding
    // has an error for each variant.
    let second = batch_with_factors([1.0, 4.0, 2.0], |k, x, y, z| k * x * y + z);
    let product = id(&with_factor, &[0]);
    let options = only(&[product], &[categories("s")]);
    let found = dependences(&with_factor, &second, &options).unwrap();
    assert!(found.iter().all(|d| d.form != DependenceForm::Scale));
}

/// Returns a batch with the column `x` and the columns of variants `a`
/// and `b`, which have one type with three variants. `positions` gives
/// the positions of the two variants of a sample. The target of a sample
/// is `(entries[g] + entries[h]) / 2 * x`.
fn batch_with_pairs(entries: [f64; 3], positions: impl Fn(usize) -> (usize, usize)) -> Batch {
    let count = 270;
    let ty = EnumTy::new(["A", "B", "C"]).unwrap();
    let x = column(1, count, 0.5, 2.0);
    let targets = x
        .iter()
        .enumerate()
        .map(|(i, x)| {
            let (g, h) = positions(i);
            0.5 * (entries[g] + entries[h]) * x
        })
        .collect();
    let variants = |select: fn((usize, usize)) -> usize| {
        (0..count)
            .map(|i| ty.variant_at(select(positions(i))).unwrap())
            .collect::<Vec<_>>()
    };
    Batch::new([("x", x)])
        .unwrap()
        .with_categories("a", ty.clone(), variants(|pair| pair.0))
        .unwrap()
        .with_categories("b", ty.clone(), variants(|pair| pair.1))
        .unwrap()
        .with_targets(targets)
        .unwrap()
}

fn pair(first: &str, second: &str) -> Regressor {
    Regressor::CategoryPair(first.to_string(), second.to_string())
}

fn with_regressors(regressors: &[Regressor]) -> DependenceOptions {
    DependenceOptions {
        regressors: Regressors::Only(regressors.to_vec()),
        ..DependenceOptions::default()
    }
}

#[test]
fn a_pair_of_columns_gives_two_embeddings_with_the_same_entries() {
    // The coefficient of `x` is the mean of one entry for each of the two
    // variants. Each pair of variants has samples.
    let n = parse("3 * x");
    let batch = batch_with_pairs([2.0, 7.0, -3.0], |i| (i % 3, (i / 3) % 3));
    let regressors = [categories("a"), categories("b"), pair("a", "b")];
    let found = dependences(&n, &batch, &with_regressors(&regressors)).unwrap();
    let best = &found[0];
    assert_eq!(
        (best.id, &best.regressor, best.form),
        (id(&n, &[0]), &pair("a", "b"), DependenceForm::SharedEntries)
    );
    // One column gives only a part of the gain.
    assert!(found[1].predicted_gain < 0.9 * best.predicted_gain);
    assert_removes_the_error(&n, &batch, best);
    let after = best.proposal.apply(&n).unwrap();
    let (Some(Node::Embed(first)), Some(Node::Embed(second))) =
        (after.get([0, 0]), after.get([0, 1]))
    else {
        panic!("{after}");
    };
    assert_eq!(
        (first.selector().ident(), second.selector().ident()),
        ("a", "b")
    );
    assert!(first.entries().eq(second.entries()), "{after}");
}

#[test]
fn a_pair_of_columns_with_no_common_variant_has_a_solution() {
    // The first column has only `A`, and the second column has only `B`
    // and `C`. The entries are not unique: a number that is added to the
    // entry of `A` and subtracted from the entries of `B` and `C` gives
    // the same sums.
    let n = parse("3 * x");
    let batch = batch_with_pairs([2.0, 7.0, -3.0], |i| (0, 1 + i % 2));
    let found = dependences(&n, &batch, &with_regressors(&[pair("a", "b")])).unwrap();
    assert_eq!(found[0].form, DependenceForm::SharedEntries);
    assert_removes_the_error(&n, &batch, &found[0]);
}

#[test]
fn the_default_regressors_have_no_pair() {
    let n = parse("3 * x");
    let batch = batch_with_pairs([2.0, 7.0, -3.0], |i| (i % 3, (i / 3) % 3));
    assert!(
        find(&n, &batch)
            .iter()
            .all(|d| d.form != DependenceForm::SharedEntries)
    );
}

#[test]
fn a_pair_of_columns_with_different_types_is_an_error() {
    let n = parse("3 * x");
    let other = EnumTy::new(["P", "Q"]).unwrap();
    let batch = batch_with_pairs([2.0, 7.0, -3.0], |i| (i % 3, (i / 3) % 3))
        .with_categories(
            "c",
            other.clone(),
            (0..270).map(|i| other.variant_at(i % 2).unwrap()),
        )
        .unwrap();
    assert_eq!(
        dependences(&n, &batch, &with_regressors(&[pair("a", "c")])),
        Err(DependenceError::DifferentTypes {
            first: "a".to_string(),
            second: "c".to_string()
        })
    );
    assert_eq!(
        dependences(&n, &batch, &with_regressors(&[pair("a", "x")])),
        Err(DependenceError::NoCategories {
            name: "x".to_string()
        })
    );
}

//! Tests of the constant fit for an expression with a sine, a cosine or a
//! remainder.

use minicas_core::ast::{Node, NodeIndex};
use minicas_stats::{Batch, BatchTrace, FitOptions, Parameter, Parameters, fit_constants};

fn parse(text: &str) -> Node {
    text.parse().unwrap()
}

/// Returns a batch with 200 values of `x` from -3 to 3 and the targets
/// `f(x)`.
fn batch(f: impl Fn(f64) -> f64) -> Batch {
    let xs: Vec<f64> = (0..200).map(|i| -3.0 + 0.03 * f64::from(i)).collect();
    let targets = xs.iter().map(|x| f(*x)).collect();
    Batch::new([("x", xs)])
        .unwrap()
        .with_targets(targets)
        .unwrap()
}

/// Returns the value of the constant at the path.
fn constant(n: &Node, path: &[usize]) -> f64 {
    let constant = n.get(path.iter().copied()).unwrap().as_const().unwrap();
    constant.value().to_f64().unwrap()
}

#[test]
fn fit_finds_the_amplitude_and_the_offset_of_a_sine() {
    let batch = batch(|x| 2.5 * x.sin() - 1.0);
    let n = parse("1 * sin(x) + 0");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
    assert!(report.final_loss < 1e-18, "{}", report.final_loss);
    assert!((constant(&report.expr, &[0, 0]) - 2.5).abs() < 1e-9);
    assert!((constant(&report.expr, &[1]) + 1.0).abs() < 1e-9);
}

#[test]
fn fit_finds_a_frequency_and_a_phase_near_the_start() {
    let batch = batch(|x| (1.3 * x + 0.5).cos());
    let n = parse("cos(1.1 * x + 0.2)");
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
    assert!(report.final_loss < 1e-12, "{}", report.final_loss);
    assert!((constant(&report.expr, &[0, 0, 0]) - 1.3).abs() < 1e-6);
    assert!((constant(&report.expr, &[0, 1]) - 0.5).abs() < 1e-6);
}

#[test]
fn fit_finds_the_scale_and_the_offset_of_a_sawtooth_with_a_known_period() {
    let batch = batch(|x| 2.5 * (x + 0.25).rem_euclid(1.5) - 1.0);
    let n = parse("1 * rem(x + 0.25, 1.5) + 0");
    // The loss is not continuous in the shift and in the period, so the
    // fit changes only the scale and the offset.
    let id = |path: &[usize]| NodeIndex::new(&n).id_at(path.iter().copied()).unwrap();
    let options = FitOptions {
        parameters: Parameters::Only(vec![
            Parameter::linear(id(&[0, 0])),
            Parameter::linear(id(&[1])),
        ]),
        ..FitOptions::default()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
    assert!(report.final_loss < 1e-18, "{}", report.final_loss);
    assert!((constant(&report.expr, &[0, 0]) - 2.5).abs() < 1e-9);
    assert!((constant(&report.expr, &[1]) + 1.0).abs() < 1e-9);
}

#[test]
fn fit_moves_a_constant_in_the_dividend_between_two_multiples() {
    // Each value of `0.5 * x + 2` is between 0 and 4, so no sample
    // crosses a multiple of the divisor during the fit.
    let batch = batch(|x| (0.5 * x + 2.0).rem_euclid(4.0));
    let n = parse("rem(0.4 * x + 1.8, 4)");
    let id = |path: &[usize]| NodeIndex::new(&n).id_at(path.iter().copied()).unwrap();
    let options = FitOptions {
        parameters: Parameters::Only(vec![
            Parameter::linear(id(&[0, 0, 0])),
            Parameter::linear(id(&[0, 1])),
        ]),
        ..FitOptions::default()
    };
    let report = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
    assert!(report.final_loss < 1e-18, "{}", report.final_loss);
    assert!((constant(&report.expr, &[0, 0, 0]) - 0.5).abs() < 1e-9);
    assert!((constant(&report.expr, &[0, 1]) - 2.0).abs() < 1e-9);
}

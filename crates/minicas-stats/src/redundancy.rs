//! The redundant directions of the parameters of an expression: the
//! changes of the constants that do not change the value of the expression
//! for any sample.
use crate::fit::{FitError, Parameters, evaluation_of, slots, solve};
use crate::float::Float;
use crate::trace::BatchTrace;
use minicas_core::ast::NodeId;

/// The settings of [redundant_directions].
///
/// ```
/// # use minicas_stats::{Parameters, RedundancyOptions};
/// let options = RedundancyOptions::default();
/// assert_eq!(options.parameters, Parameters::Constants);
/// assert_eq!(options.tolerance, 1e-9);
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct RedundancyOptions {
    /// The constants that can change. The default is each constant that
    /// [fittable_constants](crate::fittable_constants) returns.
    pub parameters: Parameters,
    /// A direction is redundant if its curvature is not larger than this
    /// value. See [RedundantDirection::curvature]. The default is 1e-9.
    /// A trace with `f32` floats has a larger rounding error, and needs a
    /// larger value, such as 1e-5.
    pub tolerance: f64,
}

impl Default for RedundancyOptions {
    fn default() -> Self {
        Self {
            parameters: Parameters::Constants,
            tolerance: 1e-9,
        }
    }
}

/// A change of the parameters that does not change the value of the
/// expression for any sample of the batch, to first order. See
/// [redundant_directions].
#[derive(Debug, Clone, PartialEq)]
pub struct RedundantDirection {
    /// The parameters that change together, in the order of the
    /// parameters, each with its weight. The weights are the ratios of the
    /// changes. The sum of the squares of the weights is 1, and the first
    /// weight is positive. A parameter with a weight of almost zero is not
    /// in the list.
    ///
    /// The weight of a parameter with [Scale::Log](crate::Scale::Log) is
    /// for the logarithm of the constant.
    pub weights: Vec<(NodeId, f64)>,
    /// The effect of the direction on the values, relative to the
    /// direction with the largest effect: the eigenvalue of the direction
    /// divided by the largest eigenvalue. The eigenvalues are those of the
    /// matrix `J^T J` after each parameter is scaled to a diagonal of 1.
    /// The curvature is zero for an exact redundant direction, up to the
    /// rounding error.
    pub curvature: f64,
}

/// A direction in the space of the parameters of a [Model].
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Direction {
    /// The weight of each parameter of the model. The sum of the squares
    /// is 1.
    pub(crate) weights: Vec<f64>,
    /// See [RedundantDirection::curvature].
    pub(crate) curvature: f64,
}

impl Direction {
    /// Returns the direction with the identifier of each parameter.
    /// `ids` holds the identifier of each parameter of the model.
    pub(crate) fn report(&self, ids: impl IntoIterator<Item = NodeId>) -> RedundantDirection {
        let largest = self.weights.iter().fold(0.0f64, |m, w| m.max(w.abs()));
        RedundantDirection {
            weights: ids
                .into_iter()
                .zip(&self.weights)
                .filter(|(_, w)| w.abs() > NEGLIGIBLE_WEIGHT * largest)
                .map(|(id, w)| (id, *w))
                .collect(),
            curvature: self.curvature,
        }
    }
}

/// A weight below this fraction of the largest weight of a direction is a
/// rounding error.
const NEGLIGIBLE_WEIGHT: f64 = 1e-8;

/// The largest number of sweeps of [symmetric_eigen]. The method converges
/// in fewer than 15 sweeps for the matrices of a fit.
const MAX_SWEEPS: usize = 64;

/// Returns the eigenvalues and the eigenvectors of a symmetric matrix, by
/// the cyclic Jacobi method. The eigenvector at a position has the
/// eigenvalue at that position, and its length is 1.
fn symmetric_eigen(mut a: Vec<Vec<f64>>) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = a.len();
    // The column `j` of `v` is the eigenvector `j`.
    let mut v: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect())
        .collect();
    // Replaces the columns `p` and `q` of each row by their rotation.
    let rotate_columns = |m: &mut [Vec<f64>], p: usize, q: usize, c: f64, s: f64| {
        m.iter_mut().for_each(|row| {
            let (x, y) = (row[p], row[q]);
            row[p] = c * x - s * y;
            row[q] = s * x + c * y;
        });
    };
    // Each rotation writes to two rows and two columns of the matrix, so
    // the loops use indices.
    for _ in 0..MAX_SWEEPS {
        let off_diagonal: f64 = (0..n)
            .flat_map(|p| (p + 1..n).map(move |q| (p, q)))
            .map(|(p, q)| a[p][q] * a[p][q])
            .sum();
        let diagonal: f64 = (0..n).map(|i| a[i][i] * a[i][i]).sum();
        if off_diagonal <= 1e-32 * diagonal || off_diagonal == 0.0 {
            break;
        }
        for p in 0..n {
            for q in p + 1..n {
                if a[p][q] == 0.0 {
                    continue;
                }
                // The rotation that makes the element at (p, q) zero.
                let theta = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
                let t = theta.signum() / (theta.abs() + (theta * theta + 1.0).sqrt());
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                rotate_columns(&mut a, p, q, c, s);
                let (row_p, row_q) = (a[p].clone(), a[q].clone());
                a[p].iter_mut()
                    .zip(row_p.iter().zip(&row_q))
                    .for_each(|(out, (x, y))| *out = c * x - s * y);
                a[q].iter_mut()
                    .zip(row_p.iter().zip(&row_q))
                    .for_each(|(out, (x, y))| *out = s * x + c * y);
                rotate_columns(&mut v, p, q, c, s);
            }
        }
    }
    let values = (0..n).map(|i| a[i][i]).collect();
    let vectors = (0..n)
        .map(|j| v.iter().map(|row| row[j]).collect())
        .collect();
    (values, vectors)
}

/// Returns the redundant directions of the parameters from the matrix
/// `J^T J`. A parameter with a diagonal of zero has no effect on any
/// sample. It is not a part of a direction.
pub(crate) fn null_directions(jtj: &[Vec<f64>], tolerance: f64) -> Vec<Direction> {
    // The parameters that have an effect, each with the square root of its
    // diagonal.
    let identified: Vec<(usize, f64)> = jtj
        .iter()
        .enumerate()
        .filter(|(i, row)| row[*i] > 0.0)
        .map(|(i, row)| (i, row[i].sqrt()))
        .collect();
    // Scale each parameter to a diagonal of 1, so the result does not
    // depend on the units of the parameters.
    let scaled: Vec<Vec<f64>> = identified
        .iter()
        .map(|(i, di)| {
            identified
                .iter()
                .map(|(j, dj)| jtj[*i][*j] / (di * dj))
                .collect()
        })
        .collect();
    let (values, vectors) = symmetric_eigen(scaled);
    let largest = values.iter().fold(0.0f64, |m, x| m.max(*x));
    values
        .iter()
        .zip(&vectors)
        .map(|(value, vector)| (value.max(0.0) / largest, vector))
        .filter(|(curvature, _)| *curvature <= tolerance)
        .map(|(curvature, vector)| {
            // Change the eigenvector of the scaled matrix to a direction
            // of the parameters.
            let mut weights = vec![0.0; jtj.len()];
            identified
                .iter()
                .zip(vector)
                .for_each(|((i, d), u)| weights[*i] = u / d);
            let length = weights.iter().map(|w| w * w).sum::<f64>().sqrt();
            let sign = weights
                .iter()
                .find(|w| w.abs() > NEGLIGIBLE_WEIGHT * length)
                .map_or(1.0, |w| w.signum());
            weights.iter_mut().for_each(|w| *w *= sign / length);
            Direction { weights, curvature }
        })
        .collect()
}

/// Returns the sum of the products of the items of two vectors.
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// Returns the sum of the directions, each multiplied by its factor.
fn combine(directions: &[Vec<f64>], factors: &[f64], len: usize) -> Vec<f64> {
    directions
        .iter()
        .zip(factors)
        .fold(vec![0.0; len], |mut sum, (direction, factor)| {
            sum.iter_mut()
                .zip(direction)
                .for_each(|(s, w)| *s += factor * w);
            sum
        })
}

/// Returns the change of the parameters along the redundant directions
/// that gives the smallest sum of the squares of the entries of
/// embeddings. `parameters` holds the value of each parameter, and
/// `is_entry` is true for each parameter that is an entry of an embedding.
///
/// Some combinations of the directions do not change an entry. For those,
/// the change gives the smallest sum of the squares of all parameters.
pub(crate) fn minimum_norm_step(
    directions: &[Direction],
    parameters: &[f64],
    is_entry: &[bool],
) -> Vec<f64> {
    let len = parameters.len();
    // Keeps the weights of the entries and sets the other weights to zero.
    let entries = |weights: &[f64]| -> Vec<f64> {
        weights
            .iter()
            .zip(is_entry)
            .map(|(w, entry)| if *entry { *w } else { 0.0 })
            .collect()
    };
    let masked: Vec<Vec<f64>> = directions.iter().map(|d| entries(&d.weights)).collect();
    // The eigenvectors of this matrix give combinations of the directions
    // that are independent for the entries. A combination with an
    // eigenvalue of zero does not change an entry.
    let gram: Vec<Vec<f64>> = masked
        .iter()
        .map(|a| masked.iter().map(|b| dot(a, b)).collect())
        .collect();
    let (values, vectors) = symmetric_eigen(gram);
    let largest = values.iter().fold(0.0f64, |m, x| m.max(*x));
    let weights: Vec<Vec<f64>> = directions.iter().map(|d| d.weights.clone()).collect();
    let combinations: Vec<(f64, Vec<f64>)> = values
        .iter()
        .zip(&vectors)
        .map(|(value, factors)| (*value, combine(&weights, factors, len)))
        .collect();
    let (with_entries, without_entries): (Vec<_>, Vec<_>) = combinations
        .into_iter()
        .partition(|(value, _)| *value > 1e-12 * largest);

    // The combinations are independent for the entries, so each one has
    // its own least-squares factor.
    let parameter_entries = entries(parameters);
    let first = with_entries
        .iter()
        .fold(vec![0.0; len], |mut step, (value, combination)| {
            let factor = -dot(&entries(combination), &parameter_entries) / value;
            step.iter_mut()
                .zip(combination)
                .for_each(|(s, w)| *s += factor * w);
            step
        });

    // Solve the normal equations for the combinations that change no
    // entry, with all parameters.
    let rest: Vec<Vec<f64>> = without_entries.into_iter().map(|(_, c)| c).collect();
    let moved: Vec<f64> = parameters.iter().zip(&first).map(|(p, s)| p + s).collect();
    let factors = solve(
        rest.iter()
            .map(|a| {
                rest.iter()
                    .map(|b| dot(a, b))
                    .chain(std::iter::once(-dot(a, &moved)))
                    .collect()
            })
            .collect(),
    )
    // The combinations are independent, so the matrix is not singular. If
    // the rounding error makes it singular, do not move along them.
    .unwrap_or_else(|| vec![0.0; rest.len()]);
    let second = combine(&rest, &factors, len);
    first.iter().zip(&second).map(|(a, b)| a + b).collect()
}

/// Returns each redundant direction of the parameters of the expression:
/// a change of the constants that does not change the value of the
/// expression for any sample of the batch.
///
/// An expression with a redundant direction has more than one set of
/// constants with the same values. An example is an embedding plus a
/// constant: an increase of each entry and the same decrease of the
/// constant change no value. [fit_constants](crate::fit_constants) then
/// returns one of these sets, and the starting constants select it.
///
/// The function does not evaluate the expression. It reads the derivative
/// of the root with respect to each parameter from the trace, so the
/// result is for the constants of the expression and for the samples of
/// the batch of the trace. The batch needs no targets. A direction can be redundant only to first
/// order: in `2 * (3 * x)`, an increase of one factor and a decrease of
/// the other change no value only for a small change.
///
/// A parameter with no effect on any sample is not a part of a direction.
/// See [FitReport::unidentified](crate::FitReport::unidentified). If the
/// expression has more than one redundant direction, each sum of the
/// directions is also redundant, and the function returns one set of
/// directions of the many that describe the same changes.
///
/// The cost grows with the cube of the number of parameters.
///
/// # Errors
///
/// Returns [FitError::NoParameters] if there is no parameter,
/// [FitError::NotAConstant], [FitError::DuplicateParameter] and
/// [FitError::NotPositive] for a parameter in the options that is not
/// valid, and [FitError::NoResiduals] if the expression has no real value
/// for any sample.
///
/// ```
/// # use minicas_core::{EnumTy, ast::{Node, NodeIndex}};
/// # use minicas_stats::{Batch, BatchTrace, RedundancyOptions, redundant_directions};
/// let n: Node = "a[Yes: 1, No: 2] + 10".parse().unwrap();
/// let answer = EnumTy::new(["Yes", "No"]).unwrap();
/// let batch = Batch::new([("x", vec![0.0, 0.0])])
///     .unwrap()
///     .with_categories("a", answer.clone(), answer.variants())
///     .unwrap();
/// let trace = BatchTrace::collect(&n, &batch);
/// let directions = redundant_directions(&trace, &RedundancyOptions::default()).unwrap();
///
/// // An increase of each entry and the same decrease of the constant
/// // change no value.
/// assert_eq!(directions.len(), 1);
/// let index = NodeIndex::new(&n);
/// let ids: Vec<_> = directions[0].weights.iter().map(|(id, _)| *id).collect();
/// let (yes, no, ten) = (index.id_at([0, 0]), index.id_at([0, 1]), index.id_at([1]));
/// assert_eq!(ids.iter().copied().map(Some).collect::<Vec<_>>(), vec![yes, no, ten]);
/// let weights: Vec<f64> = directions[0].weights.iter().map(|(_, w)| *w).collect();
/// assert!((weights[0] - weights[1]).abs() < 1e-9);
/// assert!((weights[0] + weights[2]).abs() < 1e-9);
///
/// // An embedding times a variable has one set of constants.
/// let n: Node = "a[Yes: 1, No: 2] * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0])])
///     .unwrap()
///     .with_categories("a", answer.clone(), answer.variants())
///     .unwrap();
/// let trace = BatchTrace::collect(&n, &batch);
/// assert_eq!(redundant_directions(&trace, &RedundancyOptions::default()), Ok(vec![]));
/// ```
pub fn redundant_directions<F: Float>(
    trace: &BatchTrace<'_, F>,
    options: &RedundancyOptions,
) -> Result<Vec<RedundantDirection>, FitError> {
    let slots = slots(trace.program(), trace.constants(), &options.parameters)?;
    let evaluation = evaluation_of(trace, &slots);
    if evaluation.count == 0 {
        return Err(FitError::NoResiduals);
    }
    Ok(null_directions(&evaluation.jtj, options.tolerance)
        .iter()
        .map(|direction| direction.report(slots.iter().map(|slot| slot.id)))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eigenvectors_give_the_matrix_again() {
        let a = vec![
            vec![4.0, 1.0, -2.0, 0.5],
            vec![1.0, 2.0, 0.0, 1.0],
            vec![-2.0, 0.0, 3.0, -2.0],
            vec![0.5, 1.0, -2.0, -1.0],
        ];
        let (values, vectors) = symmetric_eigen(a.clone());
        // The sum of `value * vector * vector^T` is the matrix.
        (0..4)
            .flat_map(|i| (0..4).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                let sum: f64 = values
                    .iter()
                    .zip(&vectors)
                    .map(|(value, vector)| value * vector[i] * vector[j])
                    .sum();
                assert!((sum - a[i][j]).abs() < 1e-12, "({i}, {j}): {sum}");
            });
        vectors.iter().for_each(|vector| {
            let length: f64 = vector.iter().map(|x| x * x).sum();
            assert!((length - 1.0).abs() < 1e-12);
        });
    }

    #[test]
    fn eigenvalues_of_a_known_matrix() {
        let (mut values, _) = symmetric_eigen(vec![vec![2.0, 1.0], vec![1.0, 2.0]]);
        values.sort_by(f64::total_cmp);
        assert!((values[0] - 1.0).abs() < 1e-14 && (values[1] - 3.0).abs() < 1e-14);
        assert_eq!(symmetric_eigen(Vec::new()), (vec![], vec![]));
    }

    #[test]
    fn singular_matrix_has_its_null_vector_as_a_direction() {
        // The rows are the sums of the samples (1, 1, 0) and (0, 1, 1) of
        // `J`. The vector (1, -1, 1) has no effect.
        let jtj = vec![
            vec![1.0, 1.0, 0.0],
            vec![1.0, 2.0, 1.0],
            vec![0.0, 1.0, 1.0],
        ];
        let directions = null_directions(&jtj, 1e-9);
        assert_eq!(directions.len(), 1);
        let expected = 1.0 / 3f64.sqrt();
        directions[0]
            .weights
            .iter()
            .zip([expected, -expected, expected])
            .for_each(|(w, e)| assert!((w - e).abs() < 1e-12, "{w}"));
        assert!(directions[0].curvature < 1e-15);
    }

    fn direction(weights: &[f64]) -> Direction {
        let length = dot(weights, weights).sqrt();
        Direction {
            weights: weights.iter().map(|w| w / length).collect(),
            curvature: 0.0,
        }
    }

    fn assert_close(got: &[f64], expected: &[f64]) {
        assert_eq!(got.len(), expected.len());
        got.iter()
            .zip(expected)
            .for_each(|(g, e)| assert!((g - e).abs() < 1e-12, "{got:?} is not {expected:?}"));
    }

    #[test]
    fn step_gives_the_entries_a_mean_of_zero() {
        // Two entries and an offset: the entries 5 and 7 become -1 and 1.
        let step = minimum_norm_step(
            &[direction(&[1.0, 1.0, -1.0])],
            &[5.0, 7.0, 2.0],
            &[true, true, false],
        );
        assert_close(&step, &[-6.0, -6.0, 6.0]);
    }

    #[test]
    fn step_without_entries_gives_the_smallest_parameters() {
        // The parameters (3, 1) move along (1, -1) to (2, 2).
        let step = minimum_norm_step(&[direction(&[1.0, -1.0])], &[3.0, 1.0], &[false, false]);
        assert_close(&step, &[-1.0, 1.0]);
    }

    #[test]
    fn step_uses_the_entries_first_and_then_the_other_parameters() {
        // The first direction moves the entry and the second parameter.
        // The second direction moves the last two parameters only. The
        // directions are given as two sums of them.
        let (a, b) = ([1.0, -1.0, 0.0, 0.0], [0.0, 0.0, 1.0, -1.0]);
        let mixed: Vec<Direction> = [(1.0, 1.0), (1.0, -2.0)]
            .iter()
            .map(|(x, y)| {
                let sum: Vec<f64> = a.iter().zip(&b).map(|(a, b)| x * a + y * b).collect();
                direction(&sum)
            })
            .collect();
        let step = minimum_norm_step(&mixed, &[4.0, 0.0, 6.0, 2.0], &[true, false, false, false]);
        // The entry becomes 0. The last two parameters become equal.
        assert_close(&step, &[-4.0, 4.0, -2.0, 2.0]);
    }

    #[test]
    fn step_is_zero_with_no_directions() {
        assert_close(
            &minimum_norm_step(&[], &[1.0, 2.0], &[true, false]),
            &[0.0, 0.0],
        );
    }

    #[test]
    fn parameter_with_no_effect_is_not_a_direction() {
        let jtj = vec![vec![2.0, 0.0], vec![0.0, 0.0]];
        assert_eq!(null_directions(&jtj, 1e-9), vec![]);
        assert_eq!(null_directions(&[vec![0.0]], 1e-9), vec![]);
    }
}

//! A batch of samples for an expression.
use minicas_core::ast::EvalContext;
use minicas_core::{NonFiniteFloat, TyValue};

/// An error from the construction of a [Batch].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum BatchError {
    /// A column does not have one value for each sample. The name of the
    /// target column is `target`.
    #[error("column `{name}` has {found} values, but the batch has {expected} samples")]
    LengthMismatch {
        /// The name of the column.
        name: String,
        /// The number of samples in the batch.
        expected: usize,
        /// The number of values in the column.
        found: usize,
    },
    /// A column has a value that is NaN or infinite.
    #[error("column `{name}` has a value that is not finite")]
    NonFinite {
        /// The name of the column.
        name: String,
        /// The error of the conversion.
        #[source]
        source: NonFiniteFloat,
    },
    /// Two columns have the same name.
    #[error("the batch has two columns with the name `{0}`")]
    DuplicateColumn(String),
    /// The weights for [Batch::resample] are not one for each sample, or
    /// have a value that is negative or not finite, or have a sum of zero.
    #[error("the weights are not valid for the batch")]
    InvalidWeights,
}

/// The values of one variable for each sample.
#[derive(Debug, Clone, PartialEq)]
struct Column {
    name: String,
    floats: Vec<f64>,
    /// The exact rational value of each float.
    values: Vec<TyValue>,
}

impl Column {
    /// Returns the column, or an error if a value is not finite.
    fn new(name: String, floats: Vec<f64>) -> Result<Self, BatchError> {
        match floats
            .iter()
            .map(|x| TyValue::try_from(*x))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(values) => Ok(Self {
                name,
                floats,
                values,
            }),
            Err(source) => Err(BatchError::NonFinite { name, source }),
        }
    }
}

/// A batch of samples. Each sample has a value for each variable and,
/// optionally, a target value for the expression.
///
/// Variables are rational. The batch has no boolean variables.
///
/// ```
/// # use minicas_stats::Batch;
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0]), ("y", vec![0.5, 0.5, 0.5])])
///     .unwrap()
///     .with_targets(vec![2.0, 4.0, 6.0])
///     .unwrap();
/// assert_eq!(batch.sample_count(), 3);
/// assert_eq!(batch.column("x"), Some(&[1.0, 2.0, 3.0][..]));
/// assert_eq!(batch.targets(), Some(&[2.0, 4.0, 6.0][..]));
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct Batch {
    columns: Vec<Column>,
    targets: Option<Vec<f64>>,
    sample_count: usize,
}

impl Batch {
    /// Returns a batch with one column for each variable and no targets.
    /// Each item is the name of a variable and its value for each sample.
    /// A batch with no columns has no samples.
    ///
    /// # Errors
    ///
    /// Returns [BatchError::LengthMismatch] if the columns do not have the
    /// same length, [BatchError::NonFinite] if a value is NaN or infinite,
    /// and [BatchError::DuplicateColumn] if two columns have the same name.
    pub fn new<S: Into<String>>(
        columns: impl IntoIterator<Item = (S, Vec<f64>)>,
    ) -> Result<Self, BatchError> {
        let columns = columns
            .into_iter()
            .map(|(name, floats)| Column::new(name.into(), floats))
            .collect::<Result<Vec<_>, _>>()?;
        let sample_count = columns.first().map_or(0, |column| column.floats.len());
        if let Some(column) = columns.iter().find(|c| c.floats.len() != sample_count) {
            return Err(BatchError::LengthMismatch {
                name: column.name.clone(),
                expected: sample_count,
                found: column.floats.len(),
            });
        }
        let duplicate = columns.iter().enumerate().find_map(|(i, column)| {
            columns
                .iter()
                .take(i)
                .any(|earlier| earlier.name == column.name)
                .then_some(&column.name)
        });
        match duplicate {
            Some(name) => Err(BatchError::DuplicateColumn(name.clone())),
            None => Ok(Self {
                columns,
                targets: None,
                sample_count,
            }),
        }
    }

    /// Returns the batch with a target value for each sample.
    ///
    /// # Errors
    ///
    /// Returns [BatchError::LengthMismatch] if `targets` does not have one
    /// value for each sample, and [BatchError::NonFinite] if a value is NaN
    /// or infinite.
    pub fn with_targets(self, targets: Vec<f64>) -> Result<Self, BatchError> {
        let name = || "target".to_string();
        if targets.len() != self.sample_count {
            return Err(BatchError::LengthMismatch {
                name: name(),
                expected: self.sample_count,
                found: targets.len(),
            });
        }
        if targets.iter().any(|t| !t.is_finite()) {
            return Err(BatchError::NonFinite {
                name: name(),
                source: NonFiniteFloat,
            });
        }
        Ok(Self {
            targets: Some(targets),
            ..self
        })
    }

    /// Returns the number of samples.
    pub fn sample_count(&self) -> usize {
        self.sample_count
    }

    /// Returns an iterator over the names of the variables.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.columns.iter().map(|column| column.name.as_str())
    }

    /// Returns the value of the variable for each sample, or `None` if the
    /// batch does not have the variable.
    pub fn column(&self, name: &str) -> Option<&[f64]> {
        self.columns
            .iter()
            .find(|column| column.name == name)
            .map(|column| column.floats.as_slice())
    }

    /// Returns the target value for each sample, or `None` if the batch
    /// has no targets.
    pub fn targets(&self) -> Option<&[f64]> {
        self.targets.as_deref()
    }

    /// Returns an iterator over the samples.
    pub(crate) fn samples(&self) -> impl Iterator<Item = Sample<'_>> {
        (0..self.sample_count).map(|row| Sample { batch: self, row })
    }

    /// Returns the batch with the samples at the given rows, in that
    /// order. A row can occur more than one time.
    fn select(&self, rows: &[usize]) -> Self {
        let pick = |xs: &[f64]| rows.iter().map(|row| xs[*row]).collect::<Vec<_>>();
        Self {
            columns: self
                .columns
                .iter()
                .map(|column| Column {
                    name: column.name.clone(),
                    floats: pick(&column.floats),
                    values: rows.iter().map(|row| column.values[*row].clone()).collect(),
                })
                .collect(),
            targets: self.targets.as_deref().map(pick),
            sample_count: rows.len(),
        }
    }

    /// Returns a batch of `count` samples drawn from this batch. The
    /// number of copies of a sample is in proportion to its weight.
    ///
    /// The draw is systematic and uses no random numbers: it divides the
    /// total weight into `count` equal parts and takes the sample at the
    /// middle of each part. The result is the same for the same input.
    ///
    /// # Errors
    ///
    /// Returns [BatchError::InvalidWeights] if `weights` does not have one
    /// value for each sample, if a weight is negative or not finite, or if
    /// the sum of the weights is zero.
    ///
    /// ```
    /// # use minicas_stats::Batch;
    /// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])]).unwrap();
    /// let drawn = batch.resample(&[0.0, 1.0, 3.0], 4).unwrap();
    /// assert_eq!(drawn.column("x"), Some(&[2.0, 3.0, 3.0, 3.0][..]));
    /// ```
    pub fn resample(&self, weights: &[f64], count: usize) -> Result<Self, BatchError> {
        let valid = weights.len() == self.sample_count
            && weights.iter().all(|w| w.is_finite() && *w >= 0.0);
        let cumulative: Vec<f64> = weights
            .iter()
            .scan(0.0, |total, w| {
                *total += w;
                Some(*total)
            })
            .collect();
        let total = cumulative.last().copied().unwrap_or(0.0);
        if !valid || total <= 0.0 || !total.is_finite() {
            return Err(BatchError::InvalidWeights);
        }
        let rows: Vec<usize> = (0..count)
            .map(|k| {
                let position = (k as f64 + 0.5) / count as f64 * total;
                cumulative
                    .partition_point(|c| *c <= position)
                    .min(self.sample_count - 1)
            })
            .collect();
        Ok(self.select(&rows))
    }
}

/// One sample of a [Batch]. It gives the values of the variables for an
/// evaluation.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Sample<'a> {
    batch: &'a Batch,
    row: usize,
}

impl Sample<'_> {
    /// Returns the target value of the sample, or `None` if the batch has
    /// no targets.
    pub(crate) fn target(&self) -> Option<f64> {
        self.batch
            .targets
            .as_deref()
            .and_then(|targets| targets.get(self.row).copied())
    }
}

impl EvalContext for Sample<'_> {
    fn resolve_var(&self, id: &str) -> Option<&TyValue> {
        self.batch
            .columns
            .iter()
            .find(|column| column.name == id)
            .and_then(|column| column.values.get(self.row))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use minicas_core::ast::Node;

    #[test]
    fn columns_must_have_the_same_length() {
        assert_eq!(
            Batch::new([("x", vec![1.0, 2.0]), ("y", vec![1.0])]),
            Err(BatchError::LengthMismatch {
                name: "y".to_string(),
                expected: 2,
                found: 1
            })
        );
    }

    #[test]
    fn values_must_be_finite() {
        assert!(matches!(
            Batch::new([("x", vec![1.0, f64::NAN])]),
            Err(BatchError::NonFinite { name, .. }) if name == "x"
        ));
        assert!(matches!(
            Batch::new([("x", vec![1.0])]).unwrap().with_targets(vec![f64::INFINITY]),
            Err(BatchError::NonFinite { name, .. }) if name == "target"
        ));
    }

    #[test]
    fn column_names_must_be_unique() {
        assert_eq!(
            Batch::new([("x", vec![1.0]), ("x", vec![2.0])]),
            Err(BatchError::DuplicateColumn("x".to_string()))
        );
    }

    #[test]
    fn targets_must_have_one_value_for_each_sample() {
        assert!(matches!(
            Batch::new([("x", vec![1.0, 2.0])])
                .unwrap()
                .with_targets(vec![1.0]),
            Err(BatchError::LengthMismatch {
                expected: 2,
                found: 1,
                ..
            })
        ));
    }

    #[test]
    fn batch_with_no_columns_has_no_samples() {
        let batch = Batch::new(Vec::<(String, Vec<f64>)>::new()).unwrap();
        assert_eq!(batch.sample_count(), 0);
        assert_eq!(batch.samples().count(), 0);
    }

    #[test]
    fn sample_gives_the_values_of_its_row() {
        let batch = Batch::new([("x", vec![1.0, 2.5]), ("y", vec![10.0, 20.0])])
            .unwrap()
            .with_targets(vec![7.0, 8.0])
            .unwrap();
        let n: Node = "x + y".parse().unwrap();
        let values: Vec<_> = batch
            .samples()
            .map(|s| n.finite_eval(&s).unwrap())
            .collect();
        assert_eq!(
            values,
            vec![TyValue::from(11), TyValue::try_from(22.5).unwrap()]
        );
        let targets: Vec<_> = batch.samples().map(|s| s.target()).collect();
        assert_eq!(targets, vec![Some(7.0), Some(8.0)]);
    }

    #[test]
    fn resample_keeps_targets_with_their_samples() {
        let batch = Batch::new([("x", vec![1.0, 2.0])])
            .unwrap()
            .with_targets(vec![10.0, 20.0])
            .unwrap();
        let drawn = batch.resample(&[1.0, 2.0], 3).unwrap();
        assert_eq!(drawn.column("x"), Some(&[1.0, 2.0, 2.0][..]));
        assert_eq!(drawn.targets(), Some(&[10.0, 20.0, 20.0][..]));
    }

    #[test]
    fn resample_rejects_invalid_weights() {
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        [
            vec![1.0],
            vec![1.0, -1.0],
            vec![0.0, 0.0],
            vec![1.0, f64::NAN],
        ]
        .into_iter()
        .for_each(|weights| {
            assert_eq!(batch.resample(&weights, 2), Err(BatchError::InvalidWeights));
        });
    }
}

//! A batch of samples for an expression.
use minicas_core::{EnumTy, NonFiniteFloat, Variant};
use std::sync::Arc;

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
    /// A value of a column of variants is not a variant of the enumeration
    /// type of the column.
    #[error("column `{name}` has the variant {found}, which is not a variant of {expected}")]
    WrongEnum {
        /// The name of the column.
        name: String,
        /// The enumeration type of the column.
        expected: EnumTy,
        /// The variant of a different type.
        found: Variant,
    },
}

/// The values of one variable for each sample.
#[derive(Debug, Clone, PartialEq)]
enum Data {
    /// A rational variable: the value for each sample.
    Real(Vec<f64>),
    /// A variable that selects the entry of an embedding: its enumeration
    /// type, and the position of the variant for each sample. Each
    /// position is less than the number of variants of the type.
    Category(EnumTy, Vec<u32>),
}

/// One variable and its values.
#[derive(Debug, Clone, PartialEq)]
struct Column {
    name: String,
    data: Data,
}

impl Column {
    /// Returns the column of a rational variable, or an error if a value
    /// is not finite.
    fn new(name: String, floats: Vec<f64>) -> Result<Self, BatchError> {
        if floats.iter().all(|x| x.is_finite()) {
            Ok(Self {
                name,
                data: Data::Real(floats),
            })
        } else {
            Err(BatchError::NonFinite {
                name,
                source: NonFiniteFloat,
            })
        }
    }

    /// Returns the column of a variable that selects the entry of an
    /// embedding, or an error if a variant is not of the type.
    fn categories(name: String, ty: EnumTy, variants: Vec<Variant>) -> Result<Self, BatchError> {
        match variants.iter().find(|variant| variant.ty() != &ty) {
            Some(found) => Err(BatchError::WrongEnum {
                name,
                expected: ty,
                found: found.clone(),
            }),
            None => {
                let positions = variants
                    .iter()
                    .map(|variant| {
                        u32::try_from(variant.index())
                            .expect("an enumeration type has fewer than 2^32 variants")
                    })
                    .collect();
                Ok(Self {
                    name,
                    data: Data::Category(ty, positions),
                })
            }
        }
    }

    /// Returns the number of values.
    fn len(&self) -> usize {
        match &self.data {
            Data::Real(floats) => floats.len(),
            Data::Category(_, positions) => positions.len(),
        }
    }

    /// Returns the column with the values at the given rows, in that
    /// order.
    fn select(&self, rows: &[usize]) -> Self {
        Self {
            name: self.name.clone(),
            data: match &self.data {
                Data::Real(floats) => Data::Real(rows.iter().map(|row| floats[*row]).collect()),
                Data::Category(ty, positions) => {
                    Data::Category(ty.clone(), rows.iter().map(|row| positions[*row]).collect())
                }
            },
        }
    }
}

/// A batch of samples. Each sample has a value for each variable and,
/// optionally, a target value for the expression.
///
/// A variable is rational, or it selects the entry of an embedding and has
/// a variant of an enumeration type for each sample. The batch has no
/// boolean variables.
///
/// The batch shares the values of each column and the targets with its
/// clones. A clone does not copy the values, and its cost does not depend
/// on the number of samples. To get a batch with one more column and no
/// copy of the other columns, clone the batch and call
/// [Batch::with_column] or [Batch::with_categories].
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
///
/// A batch for an expression with an embedding:
///
/// ```
/// # use minicas_core::{EnumTy, ast::Node};
/// # use minicas_stats::{BatchTrace, Batch, FitOptions, fit_constants};
/// let n: Node = "a[Yes: 0, No: 0] * x".parse().unwrap();
/// let answer = EnumTy::new(["Yes", "No"]).unwrap();
/// let (yes, no) = (answer.variant("Yes").unwrap(), answer.variant("No").unwrap());
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0, 4.0])])
///     .unwrap()
///     .with_categories("a", answer.clone(), [yes.clone(), no.clone(), yes, no])
///     .unwrap()
///     .with_targets(vec![2.0, 6.0, 6.0, 12.0])
///     .unwrap();
/// // The fit learns one entry for each variant.
/// let report = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
/// assert_eq!(report.expr, "a[Yes: 2, No: 3] * x".parse().unwrap());
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct Batch {
    /// The columns. A clone of the batch shares each column.
    columns: Vec<Arc<Column>>,
    /// The targets. A clone of the batch shares them.
    targets: Option<Arc<Vec<f64>>>,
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
            .map(|(name, floats)| Column::new(name.into(), floats).map(Arc::new))
            .collect::<Result<Vec<_>, _>>()?;
        let sample_count = columns.first().map_or(0, |column| column.len());
        if let Some(column) = columns.iter().find(|c| c.len() != sample_count) {
            return Err(BatchError::LengthMismatch {
                name: column.name.clone(),
                expected: sample_count,
                found: column.len(),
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

    /// Returns the batch with one more column, for a variable that selects
    /// the entry of an embedding. `variants` has the variant of the
    /// variable for each sample. If the batch has no columns and no
    /// targets, the column gives the number of samples.
    ///
    /// # Errors
    ///
    /// Returns [BatchError::WrongEnum] if a variant is not a variant of
    /// `ty`, [BatchError::LengthMismatch] if `variants` does not have one
    /// value for each sample, and [BatchError::DuplicateColumn] if the
    /// batch has a column with the name.
    ///
    /// ```
    /// # use minicas_core::EnumTy;
    /// # use minicas_stats::Batch;
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0])])
    ///     .unwrap()
    ///     .with_categories("a", answer.clone(), answer.variants())
    ///     .unwrap();
    /// assert_eq!(batch.names().collect::<Vec<_>>(), vec!["x", "a"]);
    /// let names: Vec<_> = batch.categories("a").unwrap().map(|v| v.to_string()).collect();
    /// assert_eq!(names, vec!["Yes", "No"]);
    /// assert_eq!(batch.column("a"), None);
    /// ```
    pub fn with_categories<S: Into<String>>(
        self,
        name: S,
        ty: EnumTy,
        variants: impl IntoIterator<Item = Variant>,
    ) -> Result<Self, BatchError> {
        Column::categories(name.into(), ty, variants.into_iter().collect())
            .and_then(|column| self.with(column))
    }

    /// Returns the batch with one more column, for a rational variable.
    /// `floats` has the value of the variable for each sample. If the
    /// batch has no columns and no targets, the column gives the number of
    /// samples.
    ///
    /// The function does not copy the other columns. A clone of a batch
    /// shares its columns, so a clone with one more column has the cost of
    /// the new column only.
    ///
    /// # Errors
    ///
    /// Returns [BatchError::NonFinite] if a value is NaN or infinite,
    /// [BatchError::LengthMismatch] if `floats` does not have one value
    /// for each sample, and [BatchError::DuplicateColumn] if the batch has
    /// a column with the name.
    ///
    /// ```
    /// # use minicas_stats::Batch;
    /// let base = Batch::new([("x", vec![1.0, 2.0])])
    ///     .unwrap()
    ///     .with_targets(vec![3.0, 5.0])
    ///     .unwrap();
    /// // Each batch shares the column `x` and the targets with `base`.
    /// let first = base.clone().with_column("s", vec![0.0, 1.0]).unwrap();
    /// let second = base.clone().with_column("s", vec![1.0, 0.0]).unwrap();
    /// assert_eq!(first.names().collect::<Vec<_>>(), vec!["x", "s"]);
    /// assert_eq!(first.column("s"), Some(&[0.0, 1.0][..]));
    /// assert_eq!(second.column("s"), Some(&[1.0, 0.0][..]));
    /// assert_eq!(second.column("x"), base.column("x"));
    /// assert_eq!(second.targets(), base.targets());
    /// ```
    pub fn with_column<S: Into<String>>(
        self,
        name: S,
        floats: Vec<f64>,
    ) -> Result<Self, BatchError> {
        Column::new(name.into(), floats).and_then(|column| self.with(column))
    }

    /// Returns the batch with one more column. If the batch has no columns
    /// and no targets, the column gives the number of samples.
    fn with(mut self, column: Column) -> Result<Self, BatchError> {
        if self.columns.is_empty() && self.targets.is_none() {
            self.sample_count = column.len();
        }
        if column.len() != self.sample_count {
            return Err(BatchError::LengthMismatch {
                found: column.len(),
                name: column.name,
                expected: self.sample_count,
            });
        }
        if self.columns.iter().any(|known| known.name == column.name) {
            return Err(BatchError::DuplicateColumn(column.name));
        }
        self.columns.push(Arc::new(column));
        Ok(self)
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
            targets: Some(Arc::new(targets)),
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

    /// Returns the value of the rational variable for each sample, or
    /// `None` if the batch has no column of rational values with the name.
    pub fn column(&self, name: &str) -> Option<&[f64]> {
        self.columns
            .iter()
            .find(|column| column.name == name)
            .and_then(|column| match &column.data {
                Data::Real(floats) => Some(floats.as_slice()),
                Data::Category(..) => None,
            })
    }

    /// Returns the variant of the variable for each sample, or `None` if
    /// the batch has no column of variants with the name. See
    /// [Batch::with_categories].
    pub fn categories(&self, name: &str) -> Option<impl ExactSizeIterator<Item = Variant> + '_> {
        self.category_positions(name).map(|(ty, positions)| {
            positions.iter().map(|position| {
                // The cast is exact: a position fits in a `usize`.
                ty.variant_at(*position as usize)
                    .expect("each position is less than the number of variants of the type")
            })
        })
    }

    /// Returns the enumeration type of the column of variants with the
    /// name, and the position of the variant for each sample. Each
    /// position is less than the number of variants of the type.
    pub(crate) fn category_positions(&self, name: &str) -> Option<(&EnumTy, &[u32])> {
        self.columns
            .iter()
            .find(|column| column.name == name)
            .and_then(|column| match &column.data {
                Data::Category(ty, positions) => Some((ty, positions.as_slice())),
                Data::Real(_) => None,
            })
    }

    /// Returns true if the batch has a column with the name.
    pub(crate) fn has_column(&self, name: &str) -> bool {
        self.columns.iter().any(|column| column.name == name)
    }

    /// Returns the target value for each sample, or `None` if the batch
    /// has no targets.
    pub fn targets(&self) -> Option<&[f64]> {
        self.targets.as_deref().map(Vec::as_slice)
    }

    /// Returns the batch with the samples at the given rows, in that
    /// order. A row can occur more than one time.
    pub(crate) fn select(&self, rows: &[usize]) -> Self {
        let pick = |xs: &[f64]| rows.iter().map(|row| xs[*row]).collect::<Vec<_>>();
        Self {
            columns: self
                .columns
                .iter()
                .map(|column| Arc::new(column.select(rows)))
                .collect(),
            targets: self.targets().map(pick).map(Arc::new),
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

#[cfg(test)]
mod tests {
    use super::*;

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
    }

    #[test]
    fn categories_are_the_variants_of_the_column() {
        let ty = EnumTy::new(["A", "B"]).unwrap();
        let variants = vec![ty.variant("B").unwrap(), ty.variant("A").unwrap()];
        let batch = Batch::new(Vec::<(String, Vec<f64>)>::new())
            .unwrap()
            .with_categories("s", ty, variants.clone())
            .unwrap();
        assert_eq!(batch.sample_count(), 2);
        assert_eq!(batch.categories("s").unwrap().collect::<Vec<_>>(), variants);
    }

    #[test]
    fn clone_with_a_column_shares_the_other_columns() {
        let base = Batch::new([("x", vec![1.0, 2.0])])
            .unwrap()
            .with_targets(vec![10.0, 20.0])
            .unwrap();
        let wider = base.clone().with_column("s", vec![3.0, 4.0]).unwrap();
        assert!(std::ptr::eq(
            base.column("x").unwrap(),
            wider.column("x").unwrap()
        ));
        assert!(std::ptr::eq(
            base.targets().unwrap(),
            wider.targets().unwrap()
        ));
        assert_eq!(base.names().collect::<Vec<_>>(), vec!["x"]);
    }

    #[test]
    fn with_column_rejects_an_invalid_column() {
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        assert_eq!(
            batch.clone().with_column("x", vec![1.0, 2.0]),
            Err(BatchError::DuplicateColumn("x".to_string()))
        );
        assert_eq!(
            batch.clone().with_column("s", vec![1.0]),
            Err(BatchError::LengthMismatch {
                name: "s".to_string(),
                expected: 2,
                found: 1
            })
        );
        assert!(matches!(
            batch.with_column("s", vec![1.0, f64::NAN]),
            Err(BatchError::NonFinite { name, .. }) if name == "s"
        ));
    }

    #[test]
    fn first_column_gives_the_number_of_samples() {
        let batch = Batch::new(Vec::<(String, Vec<f64>)>::new())
            .unwrap()
            .with_column("x", vec![1.0, 2.0, 3.0])
            .unwrap();
        assert_eq!(batch.sample_count(), 3);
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

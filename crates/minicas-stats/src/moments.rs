//! Streaming moments of a sequence of numbers.

/// The count, the mean, the central moments up to the fourth, the minimum
/// and the maximum of a sequence of numbers.
///
/// The accumulator uses constant memory. Two accumulators merge to the
/// accumulator of the two sequences together, so a batch can be split.
///
/// ```
/// # use minicas_stats::Moments;
/// let m: Moments = [1.0, 2.0, 3.0, 4.0].into_iter().collect();
/// assert_eq!(m.count(), 4);
/// assert_eq!(m.mean(), Some(2.5));
/// assert_eq!(m.variance(), Some(1.25));
/// assert_eq!((m.min(), m.max()), (Some(1.0), Some(4.0)));
///
/// let left: Moments = [1.0, 2.0].into_iter().collect();
/// let right: Moments = [3.0, 4.0].into_iter().collect();
/// assert_eq!(left.merge(&right).variance(), Some(1.25));
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Moments {
    count: u64,
    mean: f64,
    /// The sum of `(x - mean)^k` for k = 2, 3, 4.
    m2: f64,
    m3: f64,
    m4: f64,
    min: f64,
    max: f64,
}

impl Default for Moments {
    /// Returns the accumulator of an empty sequence.
    fn default() -> Self {
        Self {
            count: 0,
            mean: 0.0,
            m2: 0.0,
            m3: 0.0,
            m4: 0.0,
            min: f64::INFINITY,
            max: f64::NEG_INFINITY,
        }
    }
}

impl Moments {
    /// Returns the accumulator of the sequence with the one number `x`.
    fn of(x: f64) -> Self {
        Self {
            count: 1,
            mean: x,
            m2: 0.0,
            m3: 0.0,
            m4: 0.0,
            min: x,
            max: x,
        }
    }

    /// Adds the number to the sequence.
    pub fn push(&mut self, x: f64) {
        *self = self.merge(&Self::of(x));
    }

    /// Returns the accumulator of the two sequences together.
    pub fn merge(&self, other: &Self) -> Self {
        if self.count == 0 {
            return *other;
        }
        if other.count == 0 {
            return *self;
        }
        // The pairwise update formulas of Pébay (2008).
        let (na, nb) = (self.count as f64, other.count as f64);
        let n = na + nb;
        let delta = other.mean - self.mean;
        let delta_n = delta / n;
        Self {
            count: self.count + other.count,
            mean: self.mean + nb * delta_n,
            m2: self.m2 + other.m2 + na * nb * delta * delta_n,
            m3: self.m3
                + other.m3
                + na * nb * (na - nb) * delta * delta_n * delta_n
                + 3.0 * delta_n * (na * other.m2 - nb * self.m2),
            m4: self.m4
                + other.m4
                + na * nb * (na * na - na * nb + nb * nb) * delta * delta_n.powi(3)
                + 6.0 * delta_n * delta_n * (na * na * other.m2 + nb * nb * self.m2)
                + 4.0 * delta_n * (na * other.m3 - nb * self.m3),
            min: self.min.min(other.min),
            max: self.max.max(other.max),
        }
    }

    /// Returns the number of values in the sequence.
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Returns `value` if the sequence is not empty.
    fn if_not_empty(&self, value: f64) -> Option<f64> {
        (self.count > 0).then_some(value)
    }

    /// Returns the mean, or `None` for an empty sequence.
    pub fn mean(&self) -> Option<f64> {
        self.if_not_empty(self.mean)
    }

    /// Returns the sum of the values. The sum of an empty sequence is zero.
    pub fn sum(&self) -> f64 {
        self.mean * self.count as f64
    }

    /// Returns the sum of the squares of the values. The sum of an empty
    /// sequence is zero.
    pub fn sum_of_squares(&self) -> f64 {
        self.m2 + self.mean * self.mean * self.count as f64
    }

    /// Returns the population variance, or `None` for an empty sequence.
    pub fn variance(&self) -> Option<f64> {
        self.if_not_empty(self.m2 / self.count as f64)
    }

    /// Returns the population standard deviation, or `None` for an empty
    /// sequence.
    pub fn std_dev(&self) -> Option<f64> {
        self.variance().map(f64::sqrt)
    }

    /// Returns the skewness, or `None` if the variance is zero or the
    /// sequence is empty.
    pub fn skewness(&self) -> Option<f64> {
        (self.count > 0 && self.m2 > 0.0)
            .then(|| (self.count as f64).sqrt() * self.m3 / self.m2.powf(1.5))
    }

    /// Returns the excess kurtosis, or `None` if the variance is zero or
    /// the sequence is empty. The excess kurtosis of a normal distribution
    /// is zero.
    pub fn kurtosis(&self) -> Option<f64> {
        (self.count > 0 && self.m2 > 0.0)
            .then(|| self.count as f64 * self.m4 / (self.m2 * self.m2) - 3.0)
    }

    /// Returns the smallest value, or `None` for an empty sequence.
    pub fn min(&self) -> Option<f64> {
        self.if_not_empty(self.min)
    }

    /// Returns the largest value, or `None` for an empty sequence.
    pub fn max(&self) -> Option<f64> {
        self.if_not_empty(self.max)
    }
}

impl FromIterator<f64> for Moments {
    fn from_iter<I: IntoIterator<Item = f64>>(iter: I) -> Self {
        iter.into_iter().fold(Self::default(), |mut m, x| {
            m.push(x);
            m
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() <= 1e-9 * (1.0 + a.abs().max(b.abs()))
    }

    /// The moments of the values, from the definitions.
    fn direct(xs: &[f64]) -> (f64, f64, f64, f64) {
        let n = xs.len() as f64;
        let mean = xs.iter().sum::<f64>() / n;
        let central = |k: i32| xs.iter().map(|x| (x - mean).powi(k)).sum::<f64>() / n;
        let variance = central(2);
        (
            mean,
            variance,
            central(3) / variance.powf(1.5),
            central(4) / (variance * variance) - 3.0,
        )
    }

    const VALUES: [f64; 9] = [0.5, -3.0, 2.25, 7.0, 7.0, -0.125, 12.5, 1.0, -8.0];

    #[test]
    fn empty_sequence_has_no_statistics() {
        let m = Moments::default();
        assert_eq!(m.count(), 0);
        assert_eq!(m.mean(), None);
        assert_eq!(m.variance(), None);
        assert_eq!(m.skewness(), None);
        assert_eq!(m.kurtosis(), None);
        assert_eq!(m.min(), None);
        assert_eq!(m.max(), None);
        assert_eq!(m.sum(), 0.0);
    }

    #[test]
    fn moments_agree_with_the_definitions() {
        let m: Moments = VALUES.into_iter().collect();
        let (mean, variance, skewness, kurtosis) = direct(&VALUES);
        assert!(close(m.mean().unwrap(), mean));
        assert!(close(m.variance().unwrap(), variance));
        assert!(close(m.skewness().unwrap(), skewness));
        assert!(close(m.kurtosis().unwrap(), kurtosis));
        assert_eq!(m.min(), Some(-8.0));
        assert_eq!(m.max(), Some(12.5));
    }

    #[test]
    fn sums_agree_with_the_definitions() {
        let m: Moments = VALUES.into_iter().collect();
        assert!(close(m.sum(), VALUES.iter().sum()));
        assert!(close(
            m.sum_of_squares(),
            VALUES.iter().map(|x| x * x).sum()
        ));
    }

    #[test]
    fn merge_agrees_with_one_sequence() {
        let whole: Moments = VALUES.into_iter().collect();
        let (left, right) = VALUES.split_at(3);
        let merged = left
            .iter()
            .copied()
            .collect::<Moments>()
            .merge(&right.iter().copied().collect());
        assert_eq!(merged.count(), whole.count());
        assert!(close(merged.mean().unwrap(), whole.mean().unwrap()));
        assert!(close(merged.variance().unwrap(), whole.variance().unwrap()));
        assert!(close(merged.skewness().unwrap(), whole.skewness().unwrap()));
        assert!(close(merged.kurtosis().unwrap(), whole.kurtosis().unwrap()));
    }

    #[test]
    fn merge_with_an_empty_sequence_changes_nothing() {
        let m: Moments = VALUES.into_iter().collect();
        assert_eq!(m.merge(&Moments::default()), m);
        assert_eq!(Moments::default().merge(&m), m);
    }

    #[test]
    fn constant_sequence_has_zero_variance_and_no_shape() {
        let m: Moments = [4.0, 4.0, 4.0].into_iter().collect();
        assert_eq!(m.variance(), Some(0.0));
        assert_eq!(m.skewness(), None);
        assert_eq!(m.kurtosis(), None);
    }
}

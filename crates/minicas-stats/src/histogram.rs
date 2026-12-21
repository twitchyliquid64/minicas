//! A histogram with bins on a logarithmic scale.
use std::collections::BTreeMap;

/// The number of bins for each factor of two.
const BINS_PER_OCTAVE: f64 = 4.0;
/// The smallest and the largest bin exponent. The bins cover magnitudes
/// from 2^-32 to 2^32. A smaller or larger magnitude goes in the last bin
/// on that side.
const MIN_EXPONENT: f64 = -128.0;
const MAX_EXPONENT: f64 = 127.0;
/// The offset from the bin exponent to the absolute value of the key.
const KEY_OFFSET: i32 = 129;

/// The bin of a number in a [Histogram]. Bins have the same order as the
/// numbers that they hold.
///
/// Zero has its own bin. Each other bin holds the numbers of one sign with
/// a magnitude in `[2^(k/4), 2^((k+1)/4))` for an integer `k`.
///
/// ```
/// # use minicas_stats::BinKey;
/// let bin = BinKey::of(3.0);
/// assert!(bin.lower() <= 3.0 && 3.0 < bin.upper());
/// assert!(BinKey::of(-3.0) < BinKey::of(0.0));
/// assert!(BinKey::of(0.0) < BinKey::of(0.001));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BinKey(i32);

impl BinKey {
    /// Returns the bin of the number.
    pub fn of(x: f64) -> Self {
        if x == 0.0 || x.is_nan() {
            return Self(0);
        }
        let exponent = (x.abs().log2() * BINS_PER_OCTAVE)
            .floor()
            .clamp(MIN_EXPONENT, MAX_EXPONENT);
        // The clamp keeps the exponent in the range of an `i32`.
        let magnitude = exponent as i32 + KEY_OFFSET;
        Self(if x > 0.0 { magnitude } else { -magnitude })
    }

    /// Returns the magnitude at the given fraction of the bin, from 0 for
    /// the smallest magnitude to 1 for the largest.
    fn magnitude(self, fraction: f64) -> f64 {
        ((f64::from(self.0.abs() - KEY_OFFSET) + fraction) / BINS_PER_OCTAVE).exp2()
    }

    /// Returns the lower bound of the bin. The bound is inclusive for a
    /// bin of positive numbers.
    pub fn lower(self) -> f64 {
        match self.0.signum() {
            0 => 0.0,
            1 => self.magnitude(0.0),
            _ => -self.magnitude(1.0),
        }
    }

    /// Returns the upper bound of the bin. The bound is exclusive for a
    /// bin of positive numbers.
    pub fn upper(self) -> f64 {
        match self.0.signum() {
            0 => 0.0,
            1 => self.magnitude(1.0),
            _ => -self.magnitude(0.0),
        }
    }

    /// Returns a number in the middle of the bin, on the logarithmic scale.
    pub fn middle(self) -> f64 {
        f64::from(self.0.signum())
            * if self.0 == 0 {
                0.0
            } else {
                self.magnitude(0.5)
            }
    }
}

/// The number of values in each bin of a logarithmic scale. See [BinKey].
///
/// The histogram stores only the bins that have values. Two histograms
/// merge to the histogram of the two sequences together.
///
/// ```
/// # use minicas_stats::Histogram;
/// let h: Histogram = (1..=100).map(f64::from).collect();
/// assert_eq!(h.count(), 100);
/// let median = h.quantile(0.5).unwrap();
/// assert!((42.0..60.0).contains(&median));
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Histogram {
    bins: BTreeMap<BinKey, u64>,
    count: u64,
}

impl Histogram {
    /// Adds the number to the histogram.
    pub fn push(&mut self, x: f64) {
        *self.bins.entry(BinKey::of(x)).or_default() += 1;
        self.count += 1;
    }

    /// Returns the histogram of the two sequences together.
    pub fn merge(mut self, other: &Self) -> Self {
        other
            .bins
            .iter()
            .for_each(|(key, n)| *self.bins.entry(*key).or_default() += n);
        self.count += other.count;
        self
    }

    /// Returns the number of values in the histogram.
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Returns an iterator over the bins that have values and the number
    /// of values in each, from the smallest numbers to the largest.
    pub fn bins(&self) -> impl Iterator<Item = (BinKey, u64)> {
        self.bins.iter().map(|(key, n)| (*key, *n))
    }

    /// Returns an estimate of the quantile `q`, for `q` from 0 to 1. The
    /// estimate is the middle of the bin that contains the quantile, so its
    /// relative error is at most 9 percent for magnitudes in the range of
    /// the bins. Returns `None` for an empty histogram.
    pub fn quantile(&self, q: f64) -> Option<f64> {
        let rank = (q.clamp(0.0, 1.0) * self.count as f64).ceil().max(1.0) as u64;
        self.bins
            .iter()
            .scan(0u64, |seen, (key, n)| {
                *seen += n;
                Some((*seen, *key))
            })
            .find(|(seen, _)| *seen >= rank)
            .map(|(_, key)| key.middle())
    }
}

impl FromIterator<f64> for Histogram {
    fn from_iter<I: IntoIterator<Item = f64>>(iter: I) -> Self {
        iter.into_iter().fold(Self::default(), |mut h, x| {
            h.push(x);
            h
        })
    }
}

/// The mean of a second quantity for each bin of a first quantity. The
/// bins are the bins of a [Histogram].
///
/// The statistics of a node use this to hold the mean residual for each
/// range of the value of the node.
///
/// ```
/// # use minicas_stats::{BinKey, BinnedMean};
/// let mut b = BinnedMean::default();
/// b.push(1.0, 10.0);
/// b.push(1.0, 20.0);
/// b.push(100.0, -1.0);
/// let bins: Vec<_> = b.bins().collect();
/// assert_eq!(bins, vec![(BinKey::of(1.0), 2, 15.0), (BinKey::of(100.0), 1, -1.0)]);
/// ```
#[derive(Debug, Clone, PartialEq, Default)]
pub struct BinnedMean {
    /// The count and the sum of the second quantity for each bin.
    bins: BTreeMap<BinKey, (u64, f64)>,
}

impl BinnedMean {
    /// Adds the value `y` to the bin of `x`.
    pub fn push(&mut self, x: f64, y: f64) {
        let (count, sum) = self.bins.entry(BinKey::of(x)).or_default();
        *count += 1;
        *sum += y;
    }

    /// Returns the accumulator of the two sequences together.
    pub fn merge(mut self, other: &Self) -> Self {
        other.bins.iter().for_each(|(key, (n, y))| {
            let (count, sum) = self.bins.entry(*key).or_default();
            *count += n;
            *sum += y;
        });
        self
    }

    /// Returns an iterator over the bins that have values, from the
    /// smallest numbers to the largest. Each item is the bin, the number
    /// of values and the mean of the second quantity.
    pub fn bins(&self) -> impl Iterator<Item = (BinKey, u64, f64)> {
        self.bins
            .iter()
            .map(|(key, (n, sum))| (*key, *n, sum / *n as f64))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bin_contains_its_number() {
        [1e-9, 0.3, 1.0, 2.0, 3.7, 1024.0, 5e8]
            .into_iter()
            .flat_map(|x| [x, -x])
            .for_each(|x| {
                let bin = BinKey::of(x);
                let (lower, upper) = (bin.lower(), bin.upper());
                let slack = 1e-9 * x.abs();
                assert!(lower - slack <= x && x <= upper + slack, "{x}");
                assert!(lower < bin.middle() && bin.middle() < upper, "{x}");
            });
    }

    #[test]
    fn bins_have_the_order_of_their_numbers() {
        let xs = [-1e6, -3.0, -1e-6, 0.0, 1e-6, 3.0, 1e6];
        assert!(xs.windows(2).all(|w| BinKey::of(w[0]) < BinKey::of(w[1])));
    }

    #[test]
    fn zero_has_its_own_bin() {
        let bin = BinKey::of(0.0);
        assert_eq!((bin.lower(), bin.middle(), bin.upper()), (0.0, 0.0, 0.0));
        assert_ne!(bin, BinKey::of(f64::MIN_POSITIVE));
    }

    #[test]
    fn extreme_magnitudes_go_in_the_last_bin() {
        assert_eq!(BinKey::of(1e300), BinKey::of(1e200));
        assert_eq!(BinKey::of(1e-300), BinKey::of(1e-200));
        assert!(BinKey::of(-1e300) < BinKey::of(-1e9));
    }

    #[test]
    fn quantiles_are_close_to_the_exact_quantiles() {
        let h: Histogram = (1..=1000).map(f64::from).collect();
        [(0.1, 100.0), (0.5, 500.0), (0.9, 900.0)]
            .into_iter()
            .for_each(|(q, exact)| {
                let estimate = h.quantile(q).unwrap();
                assert!((estimate / exact - 1.0).abs() < 0.2, "{q}: {estimate}");
            });
    }

    #[test]
    fn quantile_of_mixed_signs_is_in_order() {
        let h: Histogram = [-100.0, -1.0, 0.0, 1.0, 100.0].into_iter().collect();
        assert!(h.quantile(0.0).unwrap() < -50.0);
        assert_eq!(h.quantile(0.5), Some(0.0));
        assert!(h.quantile(1.0).unwrap() > 50.0);
    }

    #[test]
    fn quantile_of_an_empty_histogram_is_none() {
        assert_eq!(Histogram::default().quantile(0.5), None);
    }

    #[test]
    fn histogram_merge_agrees_with_one_sequence() {
        let xs = [0.5, -3.0, 2.25, 7.0, 7.0, 0.0];
        let whole: Histogram = xs.into_iter().collect();
        let (left, right) = xs.split_at(2);
        let merged = left
            .iter()
            .copied()
            .collect::<Histogram>()
            .merge(&right.iter().copied().collect());
        assert_eq!(merged, whole);
    }

    #[test]
    fn binned_mean_merge_agrees_with_one_sequence() {
        let pairs = [(1.0, 2.0), (1.1, 4.0), (50.0, -1.0), (-3.0, 8.0)];
        let collect = |pairs: &[(f64, f64)]| {
            pairs.iter().fold(BinnedMean::default(), |mut b, (x, y)| {
                b.push(*x, *y);
                b
            })
        };
        let (left, right) = pairs.split_at(1);
        assert_eq!(collect(left).merge(&collect(right)), collect(&pairs));
    }
}

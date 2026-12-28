//! The float types that evaluate a program.
use std::fmt::Debug;
use std::ops::{Add, Div, Mul, Neg, Rem, Sub};

mod sealed {
    /// A trait that only this crate can implement. It prevents an
    /// implementation of [Float](super::Float) in another crate.
    pub trait Sealed {}
    impl Sealed for f32 {}
    impl Sealed for f64 {}
}

/// A float type that evaluates a [Program](crate::Program). `f32` and `f64`
/// implement this trait. No other type can implement it.
///
/// `f64` gives the smallest rounding error. `f32` uses half of the memory
/// for each value.
///
/// ```
/// # use minicas_stats::Float;
/// fn half<F: Float>(x: F) -> F {
///     x / (F::ONE + F::ONE)
/// }
/// assert_eq!(half(3.0f32), 1.5);
/// assert_eq!(half(3.0f64), 1.5);
/// assert_eq!(f32::from_f64(0.1).to_f64(), f64::from(0.1f32));
/// assert!(<f32 as Float>::EPSILON > <f64 as Float>::EPSILON);
/// ```
pub trait Float:
    sealed::Sealed
    + Copy
    + Debug
    + PartialOrd
    + Send
    + Sync
    + 'static
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Rem<Output = Self>
    + Neg<Output = Self>
{
    /// The number 0.
    const ZERO: Self;
    /// The number 1.
    const ONE: Self;
    /// The relative rounding error of one operation with this type.
    const EPSILON: f64;

    /// Returns the nearest value of this type. The result is infinite if
    /// the magnitude of `x` is too large for this type.
    fn from_f64(x: f64) -> Self;
    /// Returns the value as an `f64`. The conversion is exact.
    fn to_f64(self) -> f64;
    /// Returns true if the value is not NaN and not infinite.
    fn is_finite(self) -> bool;
    /// Returns the absolute value.
    fn abs(self) -> Self;
    /// Returns the fractional part. It is zero for an integer.
    fn fract(self) -> Self;
    /// Returns the value raised to an integer power.
    fn powi(self, exponent: i32) -> Self;
    /// Returns the value raised to a float power.
    fn powf(self, exponent: Self) -> Self;
    /// Returns the square root.
    fn sqrt(self) -> Self;
    /// Returns the cube root.
    fn cbrt(self) -> Self;
    /// Returns the natural logarithm.
    fn ln(self) -> Self;
    /// Returns the sine of the value in radians.
    fn sin(self) -> Self;
    /// Returns the cosine of the value in radians.
    fn cos(self) -> Self;
}

/// Implements [Float] for a primitive float type. The methods call the
/// inherent methods of the type with the same names.
macro_rules! impl_float {
    ($ty:ty, $from_f64:expr) => {
        impl Float for $ty {
            const ZERO: Self = 0.0;
            const ONE: Self = 1.0;
            // The conversion of the epsilon of `f32` to `f64` is exact.
            const EPSILON: f64 = <$ty>::EPSILON as f64;

            fn from_f64(x: f64) -> Self {
                $from_f64(x)
            }
            fn to_f64(self) -> f64 {
                f64::from(self)
            }
            fn is_finite(self) -> bool {
                <$ty>::is_finite(self)
            }
            fn abs(self) -> Self {
                <$ty>::abs(self)
            }
            fn fract(self) -> Self {
                <$ty>::fract(self)
            }
            fn powi(self, exponent: i32) -> Self {
                <$ty>::powi(self, exponent)
            }
            fn powf(self, exponent: Self) -> Self {
                <$ty>::powf(self, exponent)
            }
            fn sqrt(self) -> Self {
                <$ty>::sqrt(self)
            }
            fn cbrt(self) -> Self {
                <$ty>::cbrt(self)
            }
            fn ln(self) -> Self {
                <$ty>::ln(self)
            }
            fn sin(self) -> Self {
                <$ty>::sin(self)
            }
            fn cos(self) -> Self {
                <$ty>::cos(self)
            }
        }
    };
}

// The cast rounds to the nearest `f32`. A magnitude that is too large
// gives an infinite value, as the trait documents.
impl_float!(f32, |x: f64| x as f32);
impl_float!(f64, |x: f64| x);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversion_from_f64_rounds_to_the_nearest_value() {
        assert_eq!(f32::from_f64(0.5), 0.5f32);
        assert_eq!(f32::from_f64(0.1), 0.1f32);
        assert_eq!(f64::from_f64(0.1), 0.1f64);
    }

    #[test]
    fn conversion_of_a_large_magnitude_is_infinite() {
        assert!(!f32::from_f64(1e300).is_finite());
        assert!(Float::is_finite(f64::from_f64(1e300)));
    }

    #[test]
    fn roots_of_perfect_powers_are_exact() {
        assert_eq!(Float::sqrt(49.0f32), 7.0);
        assert_eq!(Float::cbrt(27.0f64), 3.0);
    }
}

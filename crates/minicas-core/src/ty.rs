use num::{BigRational, FromPrimitive, ToPrimitive, Zero};
use std::fmt;

/// The type of some data being computed on.
#[derive(Debug, Clone, Copy, Default, Eq, PartialEq, Hash)]
pub enum Ty {
    #[default]
    Rational,
    Bool,
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Ty::Rational => "rational",
            Ty::Bool => "bool",
        })
    }
}

/// Returns the types as a comma-separated list, for error messages.
pub(crate) fn ty_list(tys: &[Ty]) -> String {
    tys.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ")
}

/// Returns the name of the type, or "unknown" if the type is not known.
pub(crate) fn ty_name(ty: &Option<Ty>) -> String {
    ty.map_or_else(|| "unknown".to_string(), |ty| ty.to_string())
}

impl Ty {
    pub fn all() -> &'static [Ty] {
        &[Ty::Rational, Ty::Bool]
    }

    pub fn make_default(&self) -> TyValue {
        match self {
            Ty::Rational => TyValue::Rational(BigRational::zero()),
            Ty::Bool => TyValue::Bool(false),
        }
    }
}

/// Some constant data and its corresponding type.
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum TyValue {
    Rational(BigRational),
    Bool(bool),
}

impl Default for TyValue {
    fn default() -> Self {
        TyValue::Rational(BigRational::zero())
    }
}

impl TyValue {
    pub fn ty(&self) -> Ty {
        match self {
            TyValue::Rational(_) => Ty::Rational,
            TyValue::Bool(_) => Ty::Bool,
        }
    }

    pub fn to_usize(&self) -> Option<usize> {
        match self {
            TyValue::Rational(v) => v.to_usize(),
            _ => None,
        }
    }
    pub fn to_f32(&self) -> Option<f32> {
        match self {
            TyValue::Rational(v) => v.to_f32(),
            _ => None,
        }
    }
    pub fn to_f64(&self) -> Option<f64> {
        match self {
            TyValue::Rational(v) => v.to_f64(),
            _ => None,
        }
    }
}

impl fmt::Display for TyValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use TyValue::*;
        match self {
            Rational(v) => write!(f, "{}", v),
            Bool(v) => write!(f, "{}", v),
        }
    }
}

impl From<BigRational> for TyValue {
    fn from(input: BigRational) -> Self {
        TyValue::Rational(input)
    }
}
impl From<usize> for TyValue {
    fn from(input: usize) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
impl From<isize> for TyValue {
    fn from(input: isize) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
impl From<u32> for TyValue {
    fn from(input: u32) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
impl From<i32> for TyValue {
    fn from(input: i32) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
impl From<u64> for TyValue {
    fn from(input: u64) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
impl From<i64> for TyValue {
    fn from(input: i64) -> Self {
        TyValue::Rational(BigRational::from_integer(input.into()))
    }
}
/// An error from the conversion of a float that is NaN or infinite to a
/// [TyValue].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, thiserror::Error)]
#[error("the number is not finite")]
pub struct NonFiniteFloat;

/// Converts a finite float to its exact rational value.
///
/// # Errors
///
/// Returns [NonFiniteFloat] if the float is NaN or infinite.
///
/// ```
/// # use minicas_core::{NonFiniteFloat, TyValue};
/// # use num::BigRational;
/// assert_eq!(TyValue::try_from(0.5f32), Ok(BigRational::new(1.into(), 2.into()).into()));
/// assert_eq!(TyValue::try_from(f32::NAN), Err(NonFiniteFloat));
/// ```
impl TryFrom<f32> for TyValue {
    type Error = NonFiniteFloat;

    fn try_from(input: f32) -> Result<Self, Self::Error> {
        BigRational::from_f32(input)
            .map(TyValue::Rational)
            .ok_or(NonFiniteFloat)
    }
}

/// Converts a finite float to its exact rational value.
///
/// # Errors
///
/// Returns [NonFiniteFloat] if the float is NaN or infinite.
///
/// ```
/// # use minicas_core::{NonFiniteFloat, TyValue};
/// # use num::BigRational;
/// assert_eq!(TyValue::try_from(0.25), Ok(BigRational::new(1.into(), 4.into()).into()));
/// assert_eq!(TyValue::try_from(f64::INFINITY), Err(NonFiniteFloat));
/// ```
impl TryFrom<f64> for TyValue {
    type Error = NonFiniteFloat;

    fn try_from(input: f64) -> Result<Self, Self::Error> {
        BigRational::from_f64(input)
            .map(TyValue::Rational)
            .ok_or(NonFiniteFloat)
    }
}

impl From<bool> for TyValue {
    fn from(input: bool) -> Self {
        TyValue::Bool(input)
    }
}

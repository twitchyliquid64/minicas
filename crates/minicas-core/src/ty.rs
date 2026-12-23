use num::{BigRational, FromPrimitive, ToPrimitive, Zero};
use std::fmt;
use std::sync::Arc;

/// An error from the construction of an [EnumTy].
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum EnumTyError {
    /// The list of variant names is empty.
    #[error("an enumeration needs at least one variant")]
    Empty,
    /// Two variants have the same name.
    #[error("the enumeration has two variants with the name {0}")]
    DuplicateVariant(String),
    /// A variant name is not a letter or `_` followed by letters, digits
    /// and `_`.
    #[error("{0:?} is not a valid variant name")]
    InvalidName(String),
}

/// An enumeration type: an ordered list of variant names. A variant has no
/// fields. The list is not empty and each name occurs one time.
///
/// The type is structural. Two enumeration types are equal if they have the
/// same variant names in the same order.
///
/// ```
/// # use minicas_core::{EnumTy, EnumTyError};
/// let answer = EnumTy::new(["Yes", "No", "Maybe"]).unwrap();
/// assert_eq!(answer.len(), 3);
/// assert_eq!(answer.names().collect::<Vec<_>>(), vec!["Yes", "No", "Maybe"]);
/// assert_eq!(answer, EnumTy::new(["Yes", "No", "Maybe"]).unwrap());
/// assert_ne!(answer, EnumTy::new(["No", "Yes", "Maybe"]).unwrap());
/// assert_eq!(answer.to_string(), "{Yes, No, Maybe}");
///
/// assert_eq!(EnumTy::new(Vec::<String>::new()), Err(EnumTyError::Empty));
/// assert_eq!(
///     EnumTy::new(["Yes", "Yes"]),
///     Err(EnumTyError::DuplicateVariant("Yes".to_string()))
/// );
/// ```
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub struct EnumTy(pub(crate) Arc<[String]>);

/// Returns true if the text is a letter or `_` followed by letters, digits
/// and `_`.
fn is_variant_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl EnumTy {
    /// Returns the enumeration type with the variant names, in the given
    /// order.
    ///
    /// # Errors
    ///
    /// Returns [EnumTyError::Empty] if there are no names,
    /// [EnumTyError::InvalidName] if a name is not an identifier, and
    /// [EnumTyError::DuplicateVariant] if a name occurs two times.
    pub fn new<S: Into<String>>(names: impl IntoIterator<Item = S>) -> Result<Self, EnumTyError> {
        let names: Vec<String> = names.into_iter().map(Into::into).collect();
        if names.is_empty() {
            return Err(EnumTyError::Empty);
        }
        if let Some(name) = names.iter().find(|name| !is_variant_name(name)) {
            return Err(EnumTyError::InvalidName(name.clone()));
        }
        let duplicate = names
            .iter()
            .enumerate()
            .find(|(i, name)| names.iter().take(*i).any(|earlier| earlier == *name));
        match duplicate {
            Some((_, name)) => Err(EnumTyError::DuplicateVariant(name.clone())),
            None => Ok(Self(names.into())),
        }
    }

    /// Returns the number of variants. The number is at least one.
    // An enumeration type is never empty, so `is_empty` has no use.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns the name of each variant, in the order of the type.
    pub fn names(&self) -> impl ExactSizeIterator<Item = &str> {
        self.0.iter().map(String::as_str)
    }

    /// Returns the variant with the name, or `None` if the type has no
    /// such variant.
    ///
    /// ```
    /// # use minicas_core::EnumTy;
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// assert_eq!(answer.variant("No").unwrap().index(), 1);
    /// assert_eq!(answer.variant("Maybe"), None);
    /// ```
    pub fn variant(&self, name: &str) -> Option<Variant> {
        self.0
            .iter()
            .position(|known| known == name)
            .map(|index| Variant {
                ty: self.clone(),
                index,
            })
    }

    /// Returns the variant at the position in the order of the type, or
    /// `None` if the type has fewer variants.
    ///
    /// ```
    /// # use minicas_core::EnumTy;
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// assert_eq!(answer.variant_at(0), answer.variant("Yes"));
    /// assert_eq!(answer.variant_at(2), None);
    /// ```
    pub fn variant_at(&self, index: usize) -> Option<Variant> {
        (index < self.len()).then(|| Variant {
            ty: self.clone(),
            index,
        })
    }

    /// Returns each variant, in the order of the type.
    ///
    /// ```
    /// # use minicas_core::EnumTy;
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// let names: Vec<_> = answer.variants().map(|v| v.to_string()).collect();
    /// assert_eq!(names, vec!["Yes", "No"]);
    /// ```
    pub fn variants(&self) -> impl ExactSizeIterator<Item = Variant> + '_ {
        (0..self.len()).map(|index| Variant {
            ty: self.clone(),
            index,
        })
    }
}

impl fmt::Display for EnumTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{{}}}", self.0.join(", "))
    }
}

/// One variant of an enumeration type. Only an [EnumTy] constructs a
/// variant, so the variant is always a member of its type.
///
/// ```
/// # use minicas_core::{EnumTy, TyValue};
/// let answer = EnumTy::new(["Yes", "No", "Maybe"]).unwrap();
/// let maybe = answer.variant("Maybe").unwrap();
/// assert_eq!(maybe.name(), "Maybe");
/// assert_eq!(maybe.index(), 2);
/// assert_eq!(maybe.ty(), &answer);
/// assert_eq!(TyValue::from(maybe).to_string(), "Maybe");
/// ```
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub struct Variant {
    pub(crate) ty: EnumTy,
    /// The position of the variant in the type. It is less than the number
    /// of variants.
    pub(crate) index: usize,
}

impl Variant {
    /// Returns the enumeration type of the variant.
    pub fn ty(&self) -> &EnumTy {
        &self.ty
    }

    /// Returns the position of the variant in the order of its type.
    pub fn index(&self) -> usize {
        self.index
    }

    /// Returns the name of the variant.
    pub fn name(&self) -> &str {
        &self.ty.0[self.index]
    }
}

impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The type of some data being computed on.
#[derive(Debug, Clone, Default, Eq, PartialEq, Hash)]
pub enum Ty {
    #[default]
    Rational,
    Bool,
    /// An enumeration with the given variants.
    Enum(EnumTy),
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Rational => f.write_str("rational"),
            Ty::Bool => f.write_str("bool"),
            Ty::Enum(e) => write!(f, "enum {e}"),
        }
    }
}

/// Returns the types as a comma-separated list, for error messages.
pub(crate) fn ty_list(tys: &[Ty]) -> String {
    tys.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ")
}

/// Returns the name of the type, or "unknown" if the type is not known.
pub(crate) fn ty_name(ty: &Option<Ty>) -> String {
    ty.as_ref()
        .map_or_else(|| "unknown".to_string(), Ty::to_string)
}

impl Ty {
    /// Returns the types that have no parameter. An enumeration type is
    /// not in the list, because each list of variants is a different type.
    pub fn all() -> &'static [Ty] {
        &[Ty::Rational, Ty::Bool]
    }

    /// Returns the default value of the type: zero, false, or the first
    /// variant of an enumeration.
    pub fn make_default(&self) -> TyValue {
        match self {
            Ty::Rational => TyValue::Rational(BigRational::zero()),
            Ty::Bool => TyValue::Bool(false),
            Ty::Enum(e) => TyValue::Variant(Variant {
                ty: e.clone(),
                index: 0,
            }),
        }
    }
}

/// Some constant data and its corresponding type.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum TyValue {
    Rational(BigRational),
    Bool(bool),
    /// A variant of an enumeration.
    Variant(Variant),
}

/// Hashes a rational by its numerator and denominator.
///
/// The `Hash` implementation of `Ratio` recurses once for each term of the
/// continued fraction of the value. A constant with a long numerator and
/// denominator can have thousands of terms, and the recursion then
/// overflows the stack. A `Ratio` is always in lowest terms, so two equal
/// values have the same numerator and denominator, and `Hash` agrees with
/// `Eq`.
impl std::hash::Hash for TyValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            TyValue::Rational(r) => {
                r.numer().hash(state);
                r.denom().hash(state);
            }
            TyValue::Bool(b) => b.hash(state),
            TyValue::Variant(v) => v.hash(state),
        }
    }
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
            TyValue::Variant(v) => Ty::Enum(v.ty.clone()),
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
            Variant(v) => write!(f, "{}", v),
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

impl From<Variant> for TyValue {
    fn from(input: Variant) -> Self {
        TyValue::Variant(input)
    }
}

impl From<bool> for TyValue {
    fn from(input: bool) -> Self {
        TyValue::Bool(input)
    }
}

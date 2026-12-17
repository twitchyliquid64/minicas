//! A minimal JSON writer, used to pass reports to JavaScript.
//!
//! A [`Json`] is a value built in Rust. Its [`Display`](fmt::Display)
//! implementation writes it as JSON text. This module does not parse JSON:
//! input from JavaScript arrives as a plain string.

use std::fmt::{self, Write as _};

/// A JSON value.
#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// An integer, written without a decimal point.
    Int(i64),
    /// Any other number. A value that is not finite is written as `null`,
    /// because JSON cannot represent it.
    Number(f64),
    String(String),
    Array(Vec<Json>),
    /// The members, in insertion order.
    Object(Vec<(&'static str, Json)>),
}

impl Json {
    /// Creates an object from `members`, in the order given.
    pub fn object<const N: usize>(members: [(&'static str, Json); N]) -> Json {
        Json::Object(members.into())
    }

    /// Creates an array from `items`, converting each item to a [`Json`].
    pub fn array<T: Into<Json>>(items: impl IntoIterator<Item = T>) -> Json {
        Json::Array(items.into_iter().map(Into::into).collect())
    }

    /// Adds a member to an object.
    ///
    /// # Panics
    ///
    /// Panics if this value is not an object.
    pub fn push(&mut self, key: &'static str, value: impl Into<Json>) {
        match self {
            Json::Object(members) => members.push((key, value.into())),
            other => panic!("not an object: {other:?}"),
        }
    }
}

impl fmt::Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Int(n) => write!(f, "{n}"),
            Json::Number(n) if n.is_finite() => write!(f, "{n}"),
            Json::Number(_) => f.write_str("null"),
            Json::String(s) => string(s, f),
            Json::Array(items) => {
                f.write_char('[')?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_char(',')?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_char(']')
            }
            Json::Object(members) => {
                f.write_char('{')?;
                for (i, (key, value)) in members.iter().enumerate() {
                    if i > 0 {
                        f.write_char(',')?;
                    }
                    string(key, f)?;
                    write!(f, ":{value}")?;
                }
                f.write_char('}')
            }
        }
    }
}

/// Writes `s` as a JSON string: in double quotes, with the characters that
/// JSON requires escaped.
fn string(s: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_char('"')?;
    for c in s.chars() {
        match c {
            '"' => f.write_str("\\\"")?,
            '\\' => f.write_str("\\\\")?,
            '\n' => f.write_str("\\n")?,
            '\r' => f.write_str("\\r")?,
            '\t' => f.write_str("\\t")?,
            c if u32::from(c) < 0x20 => write!(f, "\\u{:04x}", u32::from(c))?,
            c => f.write_char(c)?,
        }
    }
    f.write_char('"')
}

impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}

impl From<f64> for Json {
    fn from(n: f64) -> Json {
        Json::Number(n)
    }
}

macro_rules! from_int {
    ($($int:ty),*) => {$(
        impl From<$int> for Json {
            fn from(n: $int) -> Json {
                Json::Int(i64::try_from(n).expect("a count that fits"))
            }
        }
    )*};
}
from_int!(i8, i32, u8, u16, u32, usize);

impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::String(s.to_owned())
    }
}

impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::String(s)
    }
}

impl From<char> for Json {
    fn from(c: char) -> Json {
        Json::String(c.to_string())
    }
}

impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(value: Option<T>) -> Json {
        value.map_or(Json::Null, Into::into)
    }
}

impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(items: Vec<T>) -> Json {
        Json::array(items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_written() {
        let value = Json::object([
            ("none", Json::Null),
            ("yes", true.into()),
            ("count", 3usize.into()),
            ("charge", (-1i8).into()),
            ("weight", 46.07.into()),
            ("whole", 2.0.into()),
            ("nan", f64::NAN.into()),
            ("list", vec![1u8, 2].into()),
            ("maybe", None::<u8>.into()),
            ("empty", Json::object([])),
        ]);
        assert_eq!(
            value.to_string(),
            r#"{"none":null,"yes":true,"count":3,"charge":-1,"weight":46.07,"whole":2,"nan":null,"list":[1,2],"maybe":null,"empty":{}}"#
        );
    }

    #[test]
    fn strings_are_escaped() {
        let value: Json = "a \"b\" \\ c\n\td\u{1}é′".into();
        assert_eq!(value.to_string(), r#""a \"b\" \\ c\n\td\u0001é′""#);
    }
}

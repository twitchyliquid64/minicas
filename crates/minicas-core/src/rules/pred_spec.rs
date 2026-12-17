use crate::ast::{Const, Node};
use crate::pred::{Predicate, PredicateOp, UnknownValueClass, ValueClass};
use serde::Deserialize;
use std::convert::TryInto;

#[derive(Deserialize, Default, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct EqualPair {
    l: Vec<usize>,
    #[serde(alias = "and")]
    r: Vec<usize>,
}

/// One or more names of [ValueClass] values in a rule file, such as
/// `is = 'even'` or `is = ['integer', 'positive']`.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(untagged)]
pub enum ValueClassNames {
    One(String),
    Many(Vec<String>),
}

impl ValueClassNames {
    /// Returns the classes with the names.
    ///
    /// # Errors
    ///
    /// Returns [UnknownValueClass] for the first name that is not a class.
    ///
    /// ```
    /// # use minicas_core::rules::ValueClassNames;
    /// # use minicas_core::pred::ValueClass;
    /// let names = ValueClassNames::Many(vec!["integer".into(), "positive".into()]);
    /// assert_eq!(
    ///     names.classes(),
    ///     Ok(vec![ValueClass::Integer, ValueClass::Positive])
    /// );
    /// ```
    pub fn classes(&self) -> Result<Vec<ValueClass>, UnknownValueClass> {
        match self {
            Self::One(name) => ValueClass::try_from(name.as_str()).map(|c| vec![c]),
            Self::Many(names) => names
                .iter()
                .map(|name| ValueClass::try_from(name.as_str()))
                .collect(),
        }
    }
}

/// Describes how a predicate is specified in a rule file.
#[derive(Deserialize, Default, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct PredSpec {
    pub op: Option<String>,
    pub not_op: Option<String>,

    #[serde(alias = "const")]
    pub const_val: Option<String>,

    /// The names of [ValueClass] values. The node matches if it has no
    /// variables and its value is in each class.
    pub is: Option<ValueClassNames>,

    #[serde(alias = "equivalent")]
    pub equal: Option<Vec<EqualPair>>,

    #[serde(alias = "operand")]
    pub lhs: Option<Box<PredSpec>>,
    pub rhs: Option<Box<PredSpec>>,

    #[serde(alias = "num_arms")]
    pub arity: Option<usize>,

    pub children: Option<Vec<PredSpec>>,
}

impl TryInto<Predicate> for PredSpec {
    type Error = String;

    fn try_into(self) -> Result<Predicate, Self::Error> {
        let mut children = match (self.lhs, self.rhs) {
            (Some(lhs), None) => vec![Some((*lhs).try_into().map_err(|e| format!("lhs: {}", e))?)],
            (Some(lhs), Some(rhs)) => vec![
                Some((*lhs).try_into().map_err(|e| format!("lhs: {}", e))?),
                Some((*rhs).try_into().map_err(|e| format!("rhs: {}", e))?),
            ],
            (None, Some(rhs)) => vec![
                None,
                Some((*rhs).try_into().map_err(|e| format!("rhs: {}", e))?),
            ],
            (None, None) => vec![],
        };
        if !children.is_empty() && self.children.is_some() {
            return Err("both lhs/rhs/operand and children[] specified".into());
        }
        if let Some(c) = self.children {
            children = c
                .into_iter()
                .enumerate()
                .map(|(i, p)| match p.try_into() {
                    Ok(p) => Ok(Some(p)),
                    Err(e) => Err(format!("children.{}: {}", i, e)),
                })
                .collect::<Result<Vec<Option<Predicate>>, Self::Error>>()?;
        }

        let equivalent = self
            .equal
            .map(|v| v.into_iter().map(|p| (p.l.into(), p.r.into())).collect())
            .unwrap_or(vec![]);

        Ok(Predicate {
            op: match self.op {
                Some(op) => Some(
                    op.as_str()
                        .try_into()
                        .map_err(|_| format!("unknown op: {}", op))?,
                ),
                None => {
                    if self.const_val.is_some() {
                        Some(PredicateOp::Const)
                    } else {
                        None
                    }
                }
            },
            not_op: match self.not_op {
                Some(not_op) => Some(
                    not_op
                        .as_str()
                        .try_into()
                        .map_err(|_| format!("unknown op: {}", not_op))?,
                ),
                None => None,
            },
            const_value: match self.const_val {
                Some(s) => match Node::try_from(s.as_str())?.as_const() {
                    Some(Const(tv)) => Some(tv.clone()),
                    None => {
                        return Err(format!("const value {} is not a constant expression", s));
                    }
                },
                None => None,
            },
            value_classes: self
                .is
                .map(|names| names.classes())
                .transpose()
                .map_err(|e| e.to_string())?
                .unwrap_or_default(),
            arity: self.arity,
            equivalent,
            children,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        TyValue,
        ast::{BinaryOp, UnaryOp},
    };
    use toml::de;

    #[test]
    fn op() {
        assert_eq!(
            de::from_str::<PredSpec>(r#"op = '/'"#).unwrap().try_into(),
            Ok(Predicate::op(PredicateOp::Binary(BinaryOp::Div)))
        );
    }
    #[test]
    fn not_op() {
        assert_eq!(
            de::from_str::<PredSpec>(r#"not_op = '*'"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                not_op: Some(PredicateOp::Binary(BinaryOp::Mul)),
                ..Predicate::default()
            })
        );
    }

    #[test]
    fn const_val() {
        assert_eq!(
            de::from_str::<PredSpec>(r#"const = '2'"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                const_value: Some(TyValue::from(2)),
                ..Predicate::op(PredicateOp::Const)
            })
        );
        assert_eq!(
            de::from_str::<PredSpec>(r#"const = 'true'"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                const_value: Some(TyValue::from(true)),
                ..Predicate::op(PredicateOp::Const)
            })
        );
    }

    #[test]
    fn value_class() {
        assert_eq!(
            de::from_str::<PredSpec>(r#"is = 'even'"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                value_classes: vec![ValueClass::Even],
                ..Predicate::default()
            })
        );
        assert_eq!(
            de::from_str::<PredSpec>(r#"is = ['integer', 'positive']"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                value_classes: vec![ValueClass::Integer, ValueClass::Positive],
                ..Predicate::default()
            })
        );
        assert_eq!(
            TryInto::<Predicate>::try_into(de::from_str::<PredSpec>(r#"is = 'prime'"#).unwrap()),
            Err("unknown value class `prime`".to_string())
        );
    }

    #[test]
    fn nested() {
        assert_eq!(
            de::from_str::<PredSpec>(r#"lhs = {const = '2'}"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                children: vec![Some(Predicate {
                    const_value: Some(TyValue::from(2)),
                    ..Predicate::op(PredicateOp::Const)
                })],
                ..Predicate::default()
            })
        );
        assert_eq!(
            de::from_str::<PredSpec>(r#"operand = {op = 'neg'}"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                children: vec![Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))],
                ..Predicate::default()
            })
        );
        assert_eq!(
            de::from_str::<PredSpec>(r#"rhs = {op = 'neg'}"#)
                .unwrap()
                .try_into(),
            Ok(Predicate {
                children: vec![
                    None,
                    Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))
                ],
                ..Predicate::default()
            })
        );
        assert_eq!(
            de::from_str::<PredSpec>(
                r#"
            	rhs = {op = 'neg'}
            	lhs = {op = 'abs'}"#
            )
            .unwrap()
            .try_into(),
            Ok(Predicate {
                children: vec![
                    Some(Predicate::op(PredicateOp::Unary(UnaryOp::Abs))),
                    Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))
                ],
                ..Predicate::default()
            })
        );
    }
}

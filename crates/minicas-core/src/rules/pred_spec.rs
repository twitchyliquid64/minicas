use super::{SpecError, parse_spec_expression};
use crate::ast::Const;
use crate::pred::{Predicate, PredicateOp, UnknownValueClass, ValueClass};
use serde::Deserialize;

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

impl TryFrom<PredSpec> for Predicate {
    type Error = SpecError;

    fn try_from(spec: PredSpec) -> Result<Self, Self::Error> {
        let operand = |p: Option<Box<PredSpec>>, field: &str| {
            p.map(|p| Predicate::try_from(*p).map_err(|e| e.in_field(field)))
                .transpose()
        };
        let (lhs, rhs) = (operand(spec.lhs, "lhs")?, operand(spec.rhs, "rhs")?);
        let operands = match (lhs, rhs) {
            (None, None) => vec![],
            (lhs, None) => vec![lhs],
            (lhs, rhs) => vec![lhs, rhs],
        };
        let children = match (operands.is_empty(), spec.children) {
            (false, Some(_)) => return Err(SpecError::OperandsAndChildren),
            (_, Some(children)) => children
                .into_iter()
                .enumerate()
                .map(|(i, p)| {
                    Predicate::try_from(p)
                        .map(Some)
                        .map_err(|e| e.in_field(format!("children.{i}")))
                })
                .collect::<Result<Vec<Option<Predicate>>, SpecError>>()?,
            (_, None) => operands,
        };

        let equivalent = spec
            .equal
            .map(|v| v.into_iter().map(|p| (p.l.into(), p.r.into())).collect())
            .unwrap_or_default();
        let op = match spec.op {
            Some(op) => Some(
                PredicateOp::try_from(op.as_str())
                    .map_err(|e| SpecError::from(e).in_field("op"))?,
            ),
            None => spec.const_val.as_ref().map(|_| PredicateOp::Const),
        };
        let not_op = spec
            .not_op
            .map(|op| {
                PredicateOp::try_from(op.as_str())
                    .map_err(|e| SpecError::from(e).in_field("not_op"))
            })
            .transpose()?;
        let const_value = spec
            .const_val
            .map(|text| match parse_spec_expression(&text)?.as_const() {
                Some(Const(value)) => Ok(value.clone()),
                None => Err(SpecError::NotConstant(text)),
            })
            .transpose()
            .map_err(|e| e.in_field("const"))?;
        let value_classes = spec
            .is
            .map(|names| names.classes())
            .transpose()
            .map_err(|e| SpecError::from(e).in_field("is"))?
            .unwrap_or_default();

        Ok(Predicate {
            op,
            not_op,
            const_value,
            value_classes,
            arity: spec.arity,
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
            Predicate::try_from(de::from_str::<PredSpec>(r#"is = 'prime'"#).unwrap()),
            Err(
                SpecError::UnknownValueClass(UnknownValueClass("prime".to_string())).in_field("is")
            )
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

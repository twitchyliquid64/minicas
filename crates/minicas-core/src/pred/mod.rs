//! Predicate rules/matching for AST nodes.
use crate::ast::{AstNode, BinaryOp, CmpOp, NodeInner, UnaryOp};
use crate::{Path, TyValue};

/// Describes a predicate on the operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PredicateOp {
    Unary(UnaryOp),
    Binary(BinaryOp),
    /// Any comparison: `==`, `<`, `<=`, `>` or `>=`.
    Comparison,
    Piecewise,
    Const,
    Var,
}

impl PredicateOp {
    /// Indicates if the operation matches that of the given [AstNode].
    pub fn matches<N: AstNode>(&self, n: &N) -> bool {
        match (self, n.as_inner()) {
            (Self::Unary(po), NodeInner::Unary(n)) => po.eq(&n.op),
            (Self::Binary(po), NodeInner::Binary(n)) => po.eq(&n.op),
            (Self::Comparison, NodeInner::Binary(n)) => matches!(n.op, BinaryOp::Cmp(_)),
            (Self::Piecewise, NodeInner::Piecewise(_)) => true,
            (Self::Const, NodeInner::Const(_)) => true,
            (Self::Var, NodeInner::Var(_)) => true,
            _ => false,
        }
    }
}

impl TryFrom<&str> for PredicateOp {
    type Error = ();

    fn try_from(s: &str) -> Result<Self, Self::Error> {
        match s {
            "const" => Ok(Self::Const),
            "var" => Ok(Self::Var),
            "piecewise" => Ok(Self::Piecewise),
            "cmp" => Ok(Self::Comparison),

            "neg" => Ok(Self::Unary(UnaryOp::Negate)),
            "abs" => Ok(Self::Unary(UnaryOp::Abs)),

            "pow" => Ok(Self::Binary(BinaryOp::Pow)),
            "root" => Ok(Self::Binary(BinaryOp::Root)),
            "pm" | "±" => Ok(Self::Binary(BinaryOp::PlusOrMinus)),
            "-" => Ok(Self::Binary(BinaryOp::Sub)),
            "+" => Ok(Self::Binary(BinaryOp::Add)),
            "/" => Ok(Self::Binary(BinaryOp::Div)),
            "*" => Ok(Self::Binary(BinaryOp::Mul)),
            "min" => Ok(Self::Binary(BinaryOp::Min)),
            "max" => Ok(Self::Binary(BinaryOp::Max)),
            "==" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::Equals))),
            "<" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::LessThan(false)))),
            "<=" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::LessThan(true)))),
            ">" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::GreaterThan(false)))),
            ">=" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::GreaterThan(true)))),
            _ => Err(()),
        }
    }
}

/// A class of constant values.
///
/// A [Predicate] with a value class matches an expression that has no
/// variables and has a value in the class.
///
/// ```
/// # use minicas_core::pred::ValueClass;
/// # use minicas_core::TyValue;
/// assert!(ValueClass::Even.contains(&TyValue::from(4)));
/// assert!(!ValueClass::Even.contains(&TyValue::from(3)));
/// assert_eq!(ValueClass::try_from("odd"), Ok(ValueClass::Odd));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueClass {
    /// An integer.
    Integer,
    /// An integer that is a multiple of two.
    Even,
    /// An integer that is not a multiple of two.
    Odd,
    /// A number greater than zero.
    Positive,
    /// A number less than zero.
    Negative,
    /// A number greater than or equal to zero.
    NonNegative,
    /// A number that is not zero.
    NonZero,
}

impl ValueClass {
    /// Returns true if the value is in the class. A boolean value is in no
    /// class.
    ///
    /// ```
    /// # use minicas_core::pred::ValueClass;
    /// # use minicas_core::TyValue;
    /// assert!(ValueClass::Negative.contains(&TyValue::from(-2)));
    /// assert!(!ValueClass::Integer.contains(&TyValue::from(0.5)));
    /// assert!(!ValueClass::NonZero.contains(&TyValue::from(true)));
    /// ```
    pub fn contains(&self, v: &TyValue) -> bool {
        use num::{Integer, Signed, Zero};
        let TyValue::Rational(r) = v else {
            return false;
        };
        match self {
            Self::Integer => r.is_integer(),
            Self::Even => r.is_integer() && r.numer().is_even(),
            Self::Odd => r.is_integer() && r.numer().is_odd(),
            Self::Positive => r.is_positive(),
            Self::Negative => r.is_negative(),
            Self::NonNegative => !r.is_negative(),
            Self::NonZero => !r.is_zero(),
        }
    }
}

/// An error from parsing the name of a [ValueClass].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("unknown value class `{0}`")]
pub struct UnknownValueClass(pub String);

impl TryFrom<&str> for ValueClass {
    type Error = UnknownValueClass;

    fn try_from(s: &str) -> Result<Self, Self::Error> {
        match s {
            "integer" => Ok(Self::Integer),
            "even" => Ok(Self::Even),
            "odd" => Ok(Self::Odd),
            "positive" => Ok(Self::Positive),
            "negative" => Ok(Self::Negative),
            "nonnegative" => Ok(Self::NonNegative),
            "nonzero" => Ok(Self::NonZero),
            _ => Err(UnknownValueClass(s.to_string())),
        }
    }
}

/// Returns true if the expression contains a `±` operator. Two equal
/// expressions with a `±` do not have the same value: each `±` chooses its
/// sign independently, so `(1 ± 1) - (1 ± 1)` has the values -2, 0 and 2.
fn has_plus_or_minus(n: &NodeInner) -> bool {
    let mut found = false;
    n.walk(false, &mut |n| {
        found |= matches!(n, NodeInner::Binary(b) if b.op == BinaryOp::PlusOrMinus);
        !found
    });
    found
}

/// Describes a predicate on an AST node.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Predicate {
    /// Match only on nodes performing the given operation.
    pub op: Option<PredicateOp>,
    /// Match only on nodes which are NOT the given operation.
    pub not_op: Option<PredicateOp>,

    /// Match if the node is a constant with some value.
    pub const_value: Option<TyValue>,

    /// Match if the node has no variables and its value is in each class.
    pub value_classes: Vec<ValueClass>,

    /// Match if the descendant nodes specified by the two paths are equal.
    pub equivalent: Vec<(Path, Path)>,

    /// Match if the descendant nodes have a certain number of children.
    ///
    /// For piecewise functions, this describes the number of conditional arms.
    pub arity: Option<usize>,

    /// Match only on nodes whos children match the given predicates respectively.
    ///
    /// A `None` value in some position means to skip considering the child in that
    /// place, for instance a `[None, Some(...)]` skips evaluation of a first operand.
    pub children: Vec<Option<Self>>,
}

impl Predicate {
    /// Creates a predicate matching only on the specified op.
    pub fn op(op: PredicateOp) -> Self {
        Self {
            op: Some(op),
            ..Default::default()
        }
    }

    /// Creates a predicate matching only the specified children.
    ///
    /// A `None` value in some position means to skip considering the child in that
    /// place, for instance a `[None, Some(...)]` skips evaluation of a first operand.
    pub fn children(children: Vec<Option<Self>>) -> Self {
        Self {
            children,
            ..Default::default()
        }
    }

    /// Indicates if the predicate matches a given [AstNode].
    pub fn matches<N: AstNode>(&self, n: &N) -> bool {
        if !self.op.map(|po| po.matches(n)).unwrap_or(true) {
            return false;
        }
        if self.not_op.map(|po| po.matches(n)).unwrap_or(false) {
            return false;
        }
        match (self.const_value.as_ref(), n.as_inner()) {
            (None, _) => {}
            (Some(v), NodeInner::Const(c)) => {
                if c.value() != v {
                    return false;
                }
            }
            (Some(_), _) => {
                return false;
            }
        }
        if !self.value_classes.is_empty() {
            // An expression with a variable fails to evaluate, so it does
            // not match.
            let in_classes = n
                .finite_eval(&())
                .is_ok_and(|v| self.value_classes.iter().all(|c| c.contains(&v)));
            if !in_classes {
                return false;
            }
        }
        if let Some(arity) = self.arity {
            if !match (arity, n.as_inner()) {
                (0, NodeInner::Const(_) | NodeInner::Var(_)) => true,
                (_, NodeInner::Const(_) | NodeInner::Var(_)) => false,
                (2, NodeInner::Binary(_)) => true,
                (_, NodeInner::Binary(_)) => false,
                (1, NodeInner::Unary(_)) => true,
                (_, NodeInner::Unary(_)) => false,
                (a, NodeInner::Piecewise(p)) => a == 2 * p.iter_branches().count(),
            } {
                return false;
            }
        }

        let all_equivalent =
            self.equivalent
                .iter()
                .all(|(l, r)| match (n.get(l.iter()), n.get(r.iter())) {
                    (Some(l), Some(r)) => l == r && !has_plus_or_minus(l),
                    _ => false,
                });
        if !all_equivalent {
            return false;
        }

        if !self.children.is_empty() {
            // TODO: piecewise shouldnt be special-cased, but supported via
            // iter_children() path.
            if let NodeInner::Piecewise(_) = n.as_inner() {
                let all_meets = self.children.iter().enumerate().all(|(i, pc)| {
                    if let Some(pc) = pc {
                        if let Some(c) = n.get(Path::with_next(i).iter()) {
                            pc.matches(c)
                        } else {
                            false
                        }
                    } else {
                        true
                    }
                });
                if !all_meets {
                    return false;
                }
            } else {
                if !self.children.iter().zip(n.iter_children()).all(|(pc, c)| {
                    if let Some(pc) = pc {
                        pc.matches(c)
                    } else {
                        true
                    }
                }) {
                    return false;
                }
            }
        }

        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Node;

    #[test]
    fn predicate_op_matches() {
        assert!(PredicateOp::Binary(BinaryOp::Add).matches(&Node::try_from("3 + 5").unwrap()),);
        assert!(!PredicateOp::Binary(BinaryOp::Add).matches(&Node::try_from("3 - 5").unwrap()),);
        assert!(!PredicateOp::Binary(BinaryOp::Add).matches(&Node::try_from("-5").unwrap()),);

        assert!(PredicateOp::Unary(UnaryOp::Negate).matches(&Node::try_from("-5").unwrap()),);
        assert!(!PredicateOp::Const.matches(&Node::try_from("-5").unwrap()),);
        assert!(PredicateOp::Const.matches(&Node::try_from("5").unwrap()),);
        assert!(PredicateOp::Piecewise.matches(&Node::try_from("{otherwise 5}").unwrap()),);
    }

    #[test]
    fn comparison_matches_each_comparison() {
        ["a == b", "a < b", "a <= b", "a > b", "a >= b"]
            .into_iter()
            .for_each(|s| assert!(PredicateOp::Comparison.matches(&Node::try_from(s).unwrap())));
        ["a + b", "a", "-(a < b)"]
            .into_iter()
            .for_each(|s| assert!(!PredicateOp::Comparison.matches(&Node::try_from(s).unwrap())));
        assert_eq!(PredicateOp::try_from("cmp"), Ok(PredicateOp::Comparison));
    }

    #[test]
    fn equivalent_matches() {
        assert!(
            Predicate {
                equivalent: vec![(vec![0].into(), vec![1].into())],
                ..Default::default()
            }
            .matches(&Node::try_from("x + x").unwrap()),
        );
        assert!(
            !Predicate {
                equivalent: vec![(vec![0].into(), vec![1].into())],
                ..Default::default()
            }
            .matches(&Node::try_from("x + 2x").unwrap()),
        );

        assert!(
            Predicate {
                equivalent: vec![(vec![0].into(), vec![1, 0].into())],
                ..Default::default()
            }
            .matches(&Node::try_from("a * (a + 1)").unwrap()),
        );
    }

    #[test]
    fn expressions_with_plus_or_minus_are_not_equivalent() {
        let same_operands = Predicate {
            equivalent: vec![(vec![0].into(), vec![1].into())],
            ..Default::default()
        };
        assert!(!same_operands.matches(&Node::try_from("(1 ± x) - (1 ± x)").unwrap()));
        assert!(!same_operands.matches(&Node::try_from("pow(x ± 1, 2) - pow(x ± 1, 2)").unwrap()));
        assert!(same_operands.matches(&Node::try_from("(1 + x) - (1 + x)").unwrap()));
    }

    #[test]
    fn children_matches() {
        assert!(
            Predicate {
                children: vec![],
                ..Default::default()
            }
            .matches(&Node::try_from("3 + 5").unwrap()),
        );
        assert!(
            Predicate {
                children: vec![None, None],
                ..Default::default()
            }
            .matches(&Node::try_from("3 + 5").unwrap()),
        );

        assert!(
            Predicate {
                op: Some(PredicateOp::Binary(BinaryOp::Add)),
                children: vec![Some(Predicate::op(PredicateOp::Const))],
                ..Default::default()
            }
            .matches(&Node::try_from("3 + 5").unwrap()),
        );

        assert!(
            !Predicate {
                op: Some(PredicateOp::Binary(BinaryOp::Add)),
                children: vec![
                    Some(Predicate::op(PredicateOp::Const)),
                    Some(Predicate::op(PredicateOp::Const))
                ],
                ..Default::default()
            }
            .matches(&Node::try_from("5 + 3 * 4").unwrap()),
        );
        assert!(
            Predicate {
                op: Some(PredicateOp::Binary(BinaryOp::Add)),
                children: vec![
                    Some(Predicate::op(PredicateOp::Const)),
                    Some(Predicate::op(PredicateOp::Binary(BinaryOp::Mul))),
                ],
                ..Default::default()
            }
            .matches(&Node::try_from("5 + 3 * 4").unwrap()),
        );
        assert!(
            Predicate {
                children: vec![Some(Predicate::op(PredicateOp::Const)), None],
                ..Default::default()
            }
            .matches(&Node::try_from("5 + 3 * 5").unwrap()),
        );

        assert!(
            !Predicate {
                children: vec![Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))],
                ..Default::default()
            }
            .matches(&Node::try_from("3 + 5").unwrap()),
        );
        assert!(
            Predicate {
                children: vec![Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))],
                ..Default::default()
            }
            .matches(&Node::try_from("-3 + 5").unwrap()),
        );

        // Test matching piecewise function arms / else case
        assert!(
            Predicate {
                children: vec![Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate)))],
                ..Default::default()
            }
            .matches(&Node::try_from("{otherwise -2}").unwrap()),
        );
        assert!(
            Predicate {
                children: vec![
                    Some(Predicate::op(PredicateOp::Const)),
                    Some(Predicate::op(PredicateOp::Binary(BinaryOp::Cmp(
                        CmpOp::LessThan(false)
                    )))),
                    Some(Predicate::op(PredicateOp::Unary(UnaryOp::Negate))),
                ],
                ..Default::default()
            }
            .matches(&Node::try_from("{1 if x < 0; otherwise -2}").unwrap()),
        );

        // Test some deeper nesting
        assert!(
            Predicate {
                children: vec![
                    Some(Predicate::children(vec![Some(Predicate::op(
                        PredicateOp::Const
                    ))])),
                    Some(Predicate::children(vec![
                        Some(Predicate::op(PredicateOp::Const)),
                        Some(Predicate::op(PredicateOp::Const))
                    ]))
                ],
                op: Some(PredicateOp::Binary(BinaryOp::Add)),
                ..Default::default()
            }
            .matches(&Node::try_from("-4 + 2 * 3").unwrap()),
        );
        assert!(
            !Predicate {
                children: vec![
                    Some(Predicate::children(vec![Some(Predicate::op(
                        PredicateOp::Const
                    ))])),
                    Some(Predicate::children(vec![Some(Predicate::op(
                        PredicateOp::Unary(UnaryOp::Negate)
                    ))]))
                ],
                ..Default::default()
            }
            .matches(&Node::try_from("-4 + 2 * 3").unwrap()),
        );
    }

    #[test]
    fn not_op() {
        assert!(
            Predicate {
                not_op: Some(PredicateOp::Binary(BinaryOp::Mul)),
                ..Default::default()
            }
            .matches(&Node::try_from("3 + 5").unwrap()),
        );
        assert!(
            !Predicate {
                not_op: Some(PredicateOp::Var),
                ..Default::default()
            }
            .matches(&Node::try_from("x").unwrap()),
        );
    }

    #[test]
    fn value_class_matches_constant_expression() {
        let even = Predicate {
            value_classes: vec![ValueClass::Even],
            ..Default::default()
        };
        assert!(even.matches(&Node::try_from("2").unwrap()));
        assert!(even.matches(&Node::try_from("-4").unwrap()));
        assert!(even.matches(&Node::try_from("1 + 1").unwrap()));
        assert!(even.matches(&Node::try_from("0").unwrap()));
        assert!(!even.matches(&Node::try_from("3").unwrap()));
        assert!(!even.matches(&Node::try_from("2x").unwrap()));
        assert!(!even.matches(&Node::try_from("1 / 0").unwrap()));
    }

    #[test]
    fn value_class_odd() {
        let odd = Predicate {
            value_classes: vec![ValueClass::Odd],
            ..Default::default()
        };
        assert!(odd.matches(&Node::try_from("3").unwrap()));
        assert!(odd.matches(&Node::try_from("-1").unwrap()));
        assert!(!odd.matches(&Node::try_from("2").unwrap()));
        assert!(!odd.matches(&Node::try_from("1.5").unwrap()));
        assert!(!odd.matches(&Node::try_from("2x + 1").unwrap()));
    }

    #[test]
    fn value_class_sign() {
        let matches = |class, s| {
            Predicate {
                value_classes: vec![class],
                ..Default::default()
            }
            .matches(&Node::try_from(s).unwrap())
        };
        assert!(matches(ValueClass::Positive, "0.5"));
        assert!(!matches(ValueClass::Positive, "0"));
        assert!(matches(ValueClass::Negative, "-0.5"));
        assert!(!matches(ValueClass::Negative, "0"));
        assert!(matches(ValueClass::NonNegative, "0"));
        assert!(!matches(ValueClass::NonNegative, "-1"));
        assert!(matches(ValueClass::NonZero, "-1"));
        assert!(!matches(ValueClass::NonZero, "0"));
        assert!(matches(ValueClass::Integer, "-7"));
        assert!(!matches(ValueClass::Integer, "1 / 2"));
        assert!(!matches(ValueClass::Integer, "true"));
    }

    #[test]
    fn value_classes_must_all_match() {
        let positive_integer = Predicate {
            value_classes: vec![ValueClass::Positive, ValueClass::Integer],
            ..Default::default()
        };
        assert!(positive_integer.matches(&Node::try_from("3").unwrap()));
        assert!(!positive_integer.matches(&Node::try_from("0.5").unwrap()));
        assert!(!positive_integer.matches(&Node::try_from("-3").unwrap()));
    }

    #[test]
    fn value_class_names() {
        assert_eq!(
            ValueClass::try_from("nonnegative"),
            Ok(ValueClass::NonNegative)
        );
        assert_eq!(
            ValueClass::try_from("prime"),
            Err(UnknownValueClass("prime".to_string()))
        );
    }

    #[test]
    fn const_value() {
        assert!(
            !Predicate {
                const_value: Some(TyValue::Bool(true)),
                ..Default::default()
            }
            .matches(&Node::try_from("3").unwrap()),
        );
        assert!(
            !Predicate {
                const_value: Some(TyValue::from(3.5)),
                ..Default::default()
            }
            .matches(&Node::try_from("3.5 + 2").unwrap()),
        );
        assert!(
            Predicate {
                const_value: Some(TyValue::from(3)),
                ..Default::default()
            }
            .matches(&Node::try_from("3").unwrap()),
        );
        assert!(
            !Predicate {
                const_value: Some(TyValue::from(4)),
                ..Default::default()
            }
            .matches(&Node::try_from("3").unwrap()),
        );
    }
}

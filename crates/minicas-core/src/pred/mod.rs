//! Predicate rules/matching for AST nodes.
use crate::ast::{BinaryOp, CmpOp, Node, UnaryOp};
use crate::{Path, TyValue};

mod sign;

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
    /// Returns the operation of the node, or `None` for an embedding. The
    /// result is the operation of the node and no other operation: for a
    /// comparison, it is the operator of the comparison, not
    /// [Comparison](Self::Comparison).
    ///
    /// ```
    /// # use minicas_core::pred::PredicateOp;
    /// # use minicas_core::ast::{BinaryOp, Node};
    /// let n: Node = "x + 2".parse().unwrap();
    /// assert_eq!(PredicateOp::of(&n), Some(PredicateOp::Binary(BinaryOp::Add)));
    /// assert_eq!(PredicateOp::of(&Node::var("x")), Some(PredicateOp::Var));
    /// ```
    pub fn of(n: &Node) -> Option<Self> {
        match n {
            Node::Unary(u) => Some(Self::Unary(u.op)),
            Node::Binary(b) => Some(Self::Binary(b.op)),
            Node::Piecewise(_) => Some(Self::Piecewise),
            Node::Const(_) => Some(Self::Const),
            Node::Var(_) => Some(Self::Var),
            Node::Embed(_) => None,
        }
    }

    /// Indicates if the operation matches that of the given [Node].
    pub fn matches(&self, n: &Node) -> bool {
        match (self, n) {
            (Self::Unary(po), Node::Unary(n)) => po.eq(&n.op),
            (Self::Binary(po), Node::Binary(n)) => po.eq(&n.op),
            (Self::Comparison, Node::Binary(n)) => matches!(n.op, BinaryOp::Cmp(_)),
            (Self::Piecewise, Node::Piecewise(_)) => true,
            (Self::Const, Node::Const(_)) => true,
            (Self::Var, Node::Var(_)) => true,
            _ => false,
        }
    }
}

/// An error from parsing the name of a [PredicateOp].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("unknown operator `{0}`")]
pub struct UnknownPredicateOp(pub String);

impl TryFrom<&str> for PredicateOp {
    type Error = UnknownPredicateOp;

    fn try_from(s: &str) -> Result<Self, Self::Error> {
        match s {
            "const" => Ok(Self::Const),
            "var" => Ok(Self::Var),
            "piecewise" => Ok(Self::Piecewise),
            "cmp" => Ok(Self::Comparison),

            "neg" => Ok(Self::Unary(UnaryOp::Negate)),
            "abs" => Ok(Self::Unary(UnaryOp::Abs)),
            "sin" => Ok(Self::Unary(UnaryOp::Sin)),
            "cos" => Ok(Self::Unary(UnaryOp::Cos)),

            "pow" => Ok(Self::Binary(BinaryOp::Pow)),
            "root" => Ok(Self::Binary(BinaryOp::Root)),
            "pm" | "±" => Ok(Self::Binary(BinaryOp::PlusOrMinus)),
            "-" => Ok(Self::Binary(BinaryOp::Sub)),
            "+" => Ok(Self::Binary(BinaryOp::Add)),
            "/" => Ok(Self::Binary(BinaryOp::Div)),
            "*" => Ok(Self::Binary(BinaryOp::Mul)),
            "min" => Ok(Self::Binary(BinaryOp::Min)),
            "max" => Ok(Self::Binary(BinaryOp::Max)),
            "rem" => Ok(Self::Binary(BinaryOp::Rem)),
            "==" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::Equals))),
            "<" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::LessThan(false)))),
            "<=" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::LessThan(true)))),
            ">" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::GreaterThan(false)))),
            ">=" => Ok(Self::Binary(BinaryOp::Cmp(CmpOp::GreaterThan(true)))),
            _ => Err(UnknownPredicateOp(s.to_string())),
        }
    }
}

/// A class of values.
///
/// A [Predicate] with a value class matches an expression with no variables
/// that has a value in the class. For the classes [Positive](Self::Positive),
/// [Negative](Self::Negative), [NonNegative](Self::NonNegative) and
/// [NonZero](Self::NonZero), the predicate also matches an expression with
/// variables, if the structure of the expression shows that each of its
/// values is in the class. For example, `|x| + 1` is positive.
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
    /// A number. A boolean value is not in this class.
    Number,
    /// The boolean value `true`.
    True,
}

impl ValueClass {
    /// Returns true if the value is in the class. A boolean value is only
    /// in the class [True](Self::True).
    ///
    /// ```
    /// # use minicas_core::pred::ValueClass;
    /// # use minicas_core::TyValue;
    /// assert!(ValueClass::Negative.contains(&TyValue::from(-2)));
    /// assert!(!ValueClass::Integer.contains(&TyValue::try_from(0.5).unwrap()));
    /// assert!(!ValueClass::NonZero.contains(&TyValue::from(true)));
    /// assert!(ValueClass::Number.contains(&TyValue::from(0)));
    /// assert!(ValueClass::True.contains(&TyValue::from(true)));
    /// ```
    pub fn contains(&self, v: &TyValue) -> bool {
        use num::{Integer, Signed, Zero};
        let r = match (self, v) {
            (Self::True, v) => return v == &TyValue::Bool(true),
            (_, TyValue::Bool(_) | TyValue::Variant(_)) => return false,
            (_, TyValue::Rational(r)) => r,
        };
        match self {
            Self::Integer => r.is_integer(),
            Self::Even => r.is_integer() && r.numer().is_even(),
            Self::Odd => r.is_integer() && r.numer().is_odd(),
            Self::Positive => r.is_positive(),
            Self::Negative => r.is_negative(),
            Self::NonNegative => !r.is_negative(),
            Self::NonZero => !r.is_zero(),
            Self::Number => true,
            Self::True => false,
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
            "number" => Ok(Self::Number),
            "true" => Ok(Self::True),
            _ => Err(UnknownValueClass(s.to_string())),
        }
    }
}

/// Returns true if the expression has the given number of operands.
///
/// A constant and a variable have no operands. A piecewise function has two
/// operands for each branch: the value and the condition.
fn has_arity(n: &Node, arity: usize) -> bool {
    match n {
        Node::Const(_) | Node::Var(_) => arity == 0,
        Node::Unary(_) => arity == 1,
        Node::Binary(_) => arity == 2,
        Node::Piecewise(p) => arity == 2 * p.iter_branches().count(),
        Node::Embed(e) => arity == e.entries.len(),
    }
}

/// Returns true if each value of the expression is in each class.
///
/// An expression with no variables has one value, and the value decides the
/// result. For another expression, the sign analysis decides the result.
fn in_classes(n: &Node, classes: &[ValueClass]) -> bool {
    match n.finite_eval(&()) {
        Ok(v) => classes.iter().all(|c| c.contains(&v)),
        Err(_) => {
            let signs = sign::signs(n);
            classes.iter().all(|c| signs.proves(*c))
        }
    }
}

/// A condition on a constant expression that a [Predicate] builds from
/// subexpressions of the node.
///
/// The condition copies subexpressions of the node into a template. It is
/// true if the result has no variables and has a value in each class. A
/// condition can compare two subexpressions: with the template `1 / 1` and
/// the class [ValueClass::Integer], the first subexpression is a multiple
/// of the second.
///
/// ```
/// # use minicas_core::pred::{Condition, ValueClass};
/// # use minicas_core::ast::Node;
/// // The exponent of the power is a multiple of the index of the root.
/// let condition = Condition {
///     template: "1 / 1".parse().unwrap(),
///     operands: vec![(vec![0, 1].into(), vec![0].into()), (vec![1].into(), vec![1].into())],
///     value_classes: vec![ValueClass::Integer],
/// };
/// assert!(condition.holds(&"root(pow(x, 6), 3)".parse().unwrap()));
/// assert!(!condition.holds(&"root(pow(x, 6), 4)".parse().unwrap()));
/// assert!(!condition.holds(&"root(pow(x, n), 3)".parse().unwrap()));
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Condition {
    /// The expression that the condition starts from.
    pub template: Node,
    /// Pairs of paths. The condition copies the subexpression of the node
    /// at the first path over the subexpression of the template at the
    /// second path.
    pub operands: Vec<(Path, Path)>,
    /// The classes that the value of the result must be in.
    pub value_classes: Vec<ValueClass>,
}

impl Condition {
    /// Returns true if the condition is true for the node. The condition is
    /// false if a path does not exist, or if the result has no single value.
    pub fn holds(&self, n: &Node) -> bool {
        self.operands
            .iter()
            .try_fold(self.template.clone(), |mut built, (from, to)| {
                *built.get_mut(to.iter())? = n.get(from.iter())?.clone();
                Some(built)
            })
            .and_then(|built| built.finite_eval(&()).ok())
            .is_some_and(|v| self.value_classes.iter().all(|c| c.contains(&v)))
    }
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

    /// Match if each value of the node is in each class. See [ValueClass].
    pub value_classes: Vec<ValueClass>,

    /// Match if the descendant nodes specified by the two paths are equal.
    /// The order of the operands of a commutative operator is not
    /// important: `a + b` is equal to `b + a`.
    pub equivalent: Vec<(Path, Path)>,

    /// Match if each condition is true for the node.
    pub conditions: Vec<Condition>,

    /// Match only on nodes that this predicate does not match.
    pub not: Option<Box<Self>>,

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

    /// Indicates if the predicate matches a given [Node].
    pub fn matches(&self, n: &Node) -> bool {
        if !self.op.map(|po| po.matches(n)).unwrap_or(true) {
            return false;
        }
        if self.not_op.map(|po| po.matches(n)).unwrap_or(false) {
            return false;
        }
        match (self.const_value.as_ref(), n) {
            (None, _) => {}
            (Some(v), Node::Const(c)) => {
                if c.value() != v {
                    return false;
                }
            }
            (Some(_), _) => {
                return false;
            }
        }
        if self.not.as_ref().is_some_and(|p| p.matches(n)) {
            return false;
        }
        if !self.value_classes.is_empty() && !in_classes(n, &self.value_classes) {
            return false;
        }
        if self.arity.is_some_and(|arity| !has_arity(n, arity)) {
            return false;
        }

        let all_equivalent =
            self.equivalent
                .iter()
                .all(|(l, r)| match (n.get(l.iter()), n.get(r.iter())) {
                    (Some(l), Some(r)) => {
                        !l.has_plus_or_minus() && crate::ast::same_up_to_order(l, r)
                    }
                    _ => false,
                });
        if !all_equivalent {
            return false;
        }
        if !self.conditions.iter().all(|c| c.holds(n)) {
            return false;
        }

        // A piecewise function must have a subexpression for each
        // predicate. For another node, a predicate with no subexpression
        // puts no condition on the node.
        // TODO: piecewise shouldnt be special-cased, but supported via
        // children() path.
        let missing_child_matches = !matches!(n, Node::Piecewise(_));
        self.children.iter().enumerate().all(|(i, pc)| {
            pc.as_ref()
                .is_none_or(|pc| n.child(i).map_or(missing_child_matches, |c| pc.matches(c)))
        })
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
    fn equivalent_ignores_the_order_of_commutative_operands() {
        let same_operands = Predicate {
            equivalent: vec![(vec![0].into(), vec![1].into())],
            ..Default::default()
        };
        assert!(same_operands.matches(&Node::try_from("max(a, b) - max(b, a)").unwrap()));
        assert!(same_operands.matches(&Node::try_from("(a + b) / (b + a)").unwrap()));
        assert!(!same_operands.matches(&Node::try_from("(a - b) / (b - a)").unwrap()));
    }

    #[test]
    fn value_class_matches_expression_with_proven_sign() {
        let nonnegative = Predicate {
            value_classes: vec![ValueClass::NonNegative],
            ..Default::default()
        };
        assert!(nonnegative.matches(&Node::try_from("2").unwrap()));
        assert!(nonnegative.matches(&Node::try_from("|x| + pow(y, 2)").unwrap()));
        assert!(!nonnegative.matches(&Node::try_from("x").unwrap()));
        assert!(!nonnegative.matches(&Node::try_from("-2").unwrap()));

        let integer = Predicate {
            value_classes: vec![ValueClass::Integer],
            ..Default::default()
        };
        assert!(!integer.matches(&Node::try_from("|x|").unwrap()));
    }

    #[test]
    fn value_class_contains() {
        let r = |n: i64, d: i64| TyValue::Rational(num::BigRational::new(n.into(), d.into()));
        use ValueClass::*;
        // Each row: a value, then the classes that contain it.
        let rows: Vec<(TyValue, Vec<ValueClass>)> = vec![
            (
                r(4, 1),
                vec![Integer, Even, Positive, NonNegative, NonZero, Number],
            ),
            (
                r(3, 1),
                vec![Integer, Odd, Positive, NonNegative, NonZero, Number],
            ),
            (r(0, 1), vec![Integer, Even, NonNegative, Number]),
            (r(-3, 1), vec![Integer, Odd, Negative, NonZero, Number]),
            (r(-4, 1), vec![Integer, Even, Negative, NonZero, Number]),
            (r(1, 2), vec![Positive, NonNegative, NonZero, Number]),
            (r(-1, 2), vec![Negative, NonZero, Number]),
            (TyValue::Bool(true), vec![True]),
            (TyValue::Bool(false), vec![]),
        ];
        let all = [
            Integer,
            Even,
            Odd,
            Positive,
            Negative,
            NonNegative,
            NonZero,
            Number,
            True,
        ];
        for (value, expected) in rows {
            for class in all {
                assert_eq!(
                    class.contains(&value),
                    expected.contains(&class),
                    "{class:?} and {value}"
                );
            }
        }
    }

    #[test]
    fn value_class_names() {
        let names = [
            ("integer", ValueClass::Integer),
            ("even", ValueClass::Even),
            ("odd", ValueClass::Odd),
            ("positive", ValueClass::Positive),
            ("negative", ValueClass::Negative),
            ("nonnegative", ValueClass::NonNegative),
            ("nonzero", ValueClass::NonZero),
            ("number", ValueClass::Number),
            ("true", ValueClass::True),
        ];
        for (name, class) in names {
            assert_eq!(ValueClass::try_from(name), Ok(class));
        }
        assert_eq!(
            ValueClass::try_from("prime"),
            Err(UnknownValueClass("prime".to_string()))
        );
    }

    #[test]
    fn value_class_of_expression_with_no_value_does_not_match() {
        for class in [
            ValueClass::Positive,
            ValueClass::NonNegative,
            ValueClass::NonZero,
            ValueClass::Number,
            ValueClass::Integer,
        ] {
            let predicate = Predicate {
                value_classes: vec![class],
                ..Default::default()
            };
            assert!(!predicate.matches(&Node::try_from("1 / 0").unwrap()));
            assert!(!predicate.matches(&Node::try_from("sqrt(-4)").unwrap()));
            assert!(!predicate.matches(&Node::try_from("|x| / 0").unwrap()));
        }
    }

    #[test]
    fn value_class_of_constant_expression_uses_its_value() {
        let matches = |class, s: &str| {
            Predicate {
                value_classes: vec![class],
                ..Default::default()
            }
            .matches(&Node::try_from(s).unwrap())
        };
        assert!(matches(ValueClass::Even, "1 + 1"));
        assert!(matches(ValueClass::Number, "1 / 2"));
        assert!(!matches(ValueClass::Number, "1 < 2"));
        assert!(matches(ValueClass::True, "1 < 2"));
        assert!(!matches(ValueClass::True, "2 < 1"));
        assert!(!matches(ValueClass::Number, "x"));
        // A value of `1 ± 1` is zero.
        assert!(!matches(ValueClass::Positive, "1 ± 1"));
        // The sign analysis does not compare the sizes of the operands.
        assert!(!matches(ValueClass::Positive, "2 ± 1"));
        assert!(matches(ValueClass::NonNegative, "|x| ± 0"));
    }

    #[test]
    fn condition_with_boolean_template() {
        // The root of the first operand is exact.
        let exact_root = Condition {
            template: Node::try_from("pow(root(1, 2), 2) == 1").unwrap(),
            operands: vec![
                (vec![0].into(), vec![0, 0, 0].into()),
                (vec![0].into(), vec![1].into()),
            ],
            value_classes: vec![ValueClass::True],
        };
        assert!(exact_root.holds(&Node::try_from("4 + x").unwrap()));
        assert!(exact_root.holds(&Node::try_from("0.25 + x").unwrap()));
        assert!(!exact_root.holds(&Node::try_from("2 + x").unwrap()));
        assert!(!exact_root.holds(&Node::try_from("y + x").unwrap()));
        // The nearest `f64` value of this root is an integer, but the root
        // is not exact.
        assert!(!exact_root.holds(&Node::try_from("(pow(10, 40) + 1) + x").unwrap()));
    }

    #[test]
    fn condition_is_false_for_a_missing_template_path_or_many_values() {
        let condition = |operands: Vec<(Path, Path)>| Condition {
            template: Node::try_from("1 / 1").unwrap(),
            operands,
            value_classes: vec![ValueClass::Number],
        };
        let n = Node::try_from("root(pow(x, 4), 2)").unwrap();
        assert!(condition(vec![]).holds(&n));
        assert!(!condition(vec![(vec![1].into(), vec![2].into())]).holds(&n));
        let many = Node::try_from("root(pow(x, 4), 2 ± 1)").unwrap();
        assert!(!condition(vec![(vec![1].into(), vec![1].into())]).holds(&many));
    }

    #[test]
    fn nested_not() {
        // The node is not a number that is not an integer.
        let predicate = Predicate {
            not: Some(Box::new(Predicate {
                value_classes: vec![ValueClass::Number],
                not: Some(Box::new(Predicate {
                    value_classes: vec![ValueClass::Integer],
                    ..Default::default()
                })),
                ..Default::default()
            })),
            ..Default::default()
        };
        assert!(predicate.matches(&Node::try_from("2").unwrap()));
        assert!(predicate.matches(&Node::try_from("x").unwrap()));
        assert!(predicate.matches(&Node::try_from("4 / 2").unwrap()));
        assert!(!predicate.matches(&Node::try_from("0.5").unwrap()));
        assert!(!predicate.matches(&Node::try_from("1 / 2").unwrap()));
    }

    #[test]
    fn not_matches_nodes_that_the_inner_predicate_does_not_match() {
        let not_zero = Predicate {
            not: Some(Box::new(Predicate {
                const_value: Some(TyValue::from(0)),
                ..Predicate::op(PredicateOp::Const)
            })),
            ..Default::default()
        };
        assert!(not_zero.matches(&Node::try_from("x").unwrap()));
        assert!(not_zero.matches(&Node::try_from("1").unwrap()));
        assert!(!not_zero.matches(&Node::try_from("0").unwrap()));
    }

    #[test]
    fn condition_needs_each_path() {
        let condition = Condition {
            template: Node::try_from("1 / 1").unwrap(),
            operands: vec![
                (vec![0, 1].into(), vec![0].into()),
                (vec![1].into(), vec![1].into()),
            ],
            value_classes: vec![ValueClass::Integer],
        };
        assert!(condition.holds(&Node::try_from("root(pow(x, 4), 2)").unwrap()));
        assert!(!condition.holds(&Node::try_from("root(x, 4)").unwrap()));
        assert!(!condition.holds(&Node::try_from("root(pow(x, 4), 0)").unwrap()));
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
                const_value: Some(TyValue::try_from(3.5).unwrap()),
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

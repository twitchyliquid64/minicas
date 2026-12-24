//! Defines the syntax and processing for the rules engine: used by the `minicas_crs` crate.

use crate::TyValue;
use crate::ast::{BinaryOp, Const, Node, Order, ParseError, Unary};
use crate::pred::{Predicate, PredicateOp, UnknownPredicateOp, UnknownValueClass};
use serde::{Deserialize, Deserializer};

mod pred_spec;
pub use pred_spec::{ConditionSpec, PredSpec, ValueClassNames};

/// An error in the specification of a rule.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SpecError {
    /// A field of the specification has an error. The string is the name
    /// of the field, such as `lhs` or `children.1`.
    #[error("{field}: {source}")]
    Field {
        field: String,
        #[source]
        source: Box<SpecError>,
    },
    /// A predicate has `lhs` or `rhs`, and also `children`.
    #[error("a predicate cannot have both `lhs` or `rhs` and `children`")]
    OperandsAndChildren,
    /// The name of an operator is not known.
    #[error(transparent)]
    UnknownOp(#[from] UnknownPredicateOp),
    /// The name of a value class is not known.
    #[error(transparent)]
    UnknownValueClass(#[from] UnknownValueClass),
    /// The text of a `const` field is an expression that is not a constant.
    #[error("`{0}` is not a constant")]
    NotConstant(String),
    /// The text of an expression cannot be parsed.
    #[error("cannot parse `{text}`")]
    Parse {
        text: String,
        #[source]
        source: ParseError,
    },
    /// The rule is commutative, but its operator is not commutative.
    #[error("a commutative rule must match a commutative operator")]
    NotCommutative,
}

impl SpecError {
    /// Returns the error as the error of the named field.
    fn in_field(self, field: impl Into<String>) -> Self {
        Self::Field {
            field: field.into(),
            source: Box::new(self),
        }
    }
}

/// Parses the text of an expression in a specification.
fn parse_spec_expression(text: &str) -> Result<Node, SpecError> {
    Node::try_from(text).map_err(|source| SpecError::Parse {
        text: text.to_string(),
        source,
    })
}

/// Describes a rule test, which consists of the expected AST
/// before and after applying a rule.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct TestSpec {
    pub from: String,
    pub to: String,
}

impl TryFrom<TestSpec> for (Node, Node) {
    type Error = SpecError;

    fn try_from(s: TestSpec) -> Result<Self, Self::Error> {
        Ok((
            parse_spec_expression(&s.from)?,
            parse_spec_expression(&s.to)?,
        ))
    }
}

fn deserialize_ast_str<'de, D>(deserializer: D) -> Result<Node, D::Error>
where
    D: Deserializer<'de>,
{
    let buf = String::deserialize(deserializer)?;

    Node::try_from(buf.as_str()).map_err(serde::de::Error::custom)
}

/// Describes the action to perform when a rule matches.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields, untagged)]
pub enum RuleActionSpec {
    /// Overwrite a part of the AST with a node elsewhere in the AST.
    Replace {
        /// The indexing sequence to fetch the node to be written.
        ///
        /// See [Node::get](crate::ast::Node::get) for more details on indexing.
        from: Vec<usize>,
        /// The indexing sequence the node should be written to.
        ///
        /// See [Node::get](crate::ast::Node::get) for more details on indexing.
        to: Vec<usize>,
    },
    /// Swaps two nodes in the AST.
    Swap { swap: (Vec<usize>, Vec<usize>) },
    /// Constructs a replacement node by starting from some base
    /// and performing actions against it from the original node.
    Rewrite {
        #[serde(deserialize_with = "deserialize_ast_str")]
        base: Node,
        replace: Vec<(Vec<usize>, Vec<usize>)>,
        #[serde(default)]
        fold: Vec<Vec<usize>>,
    },
    /// Overwrites a part of the AST with a fixed expression.
    Set {
        /// The indexing sequence the expression should be written to.
        set: Vec<usize>,
        /// The expression to write.
        #[serde(deserialize_with = "deserialize_ast_str")]
        value: Node,
    },
    /// Perform multiple actions in order.
    Multi(Vec<Self>),
}

/// An error from applying a rule action to a node.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ActionError {
    /// The node has no descendant at the path. The path is a list of
    /// operand indices, as [Node::get](crate::ast::Node::get) uses.
    #[error("no node at path {0:?}")]
    NoNodeAtPath(Vec<usize>),
}

/// Returns the descendant of `n` at `path`.
fn node_at<'a>(n: &'a Node, path: &[usize]) -> Result<&'a Node, ActionError> {
    n.get(path.iter().copied())
        .ok_or_else(|| ActionError::NoNodeAtPath(path.to_vec()))
}

/// Returns the descendant of `n` at `path`, as a mutable reference.
fn node_at_mut<'a>(n: &'a mut Node, path: &[usize]) -> Result<&'a mut Node, ActionError> {
    n.get_mut(path.iter().copied())
        .ok_or_else(|| ActionError::NoNodeAtPath(path.to_vec()))
}

/// Writes each negative constant in `n` as the negation of a positive
/// constant. The parser gives this form for a negative number, so the result
/// of a rule can be equal to a parsed expression.
fn negate_negative_constants(n: &mut Node) {
    use num::Signed;
    n.walk_mut(Order::Post, &mut |n| {
        let positive = match n.as_const().map(Const::value) {
            Some(TyValue::Rational(r)) if r.is_negative() => Some(-r),
            _ => None,
        };
        if let Some(positive) = positive {
            *n = Node::Unary(Unary::negate(Node::constant(positive)));
        }
    });
}

impl RuleActionSpec {
    /// Applies the action to the given node.
    ///
    /// # Errors
    ///
    /// Returns [ActionError::NoNodeAtPath] if a path in the action does not
    /// name a node. The node can be partly changed when an error occurs.
    pub fn apply(&self, n: &mut Node) -> Result<(), ActionError> {
        match self {
            Self::Replace { from, to } => {
                let from = node_at(n, from)?.clone();
                *node_at_mut(n, to)? = from;
            }
            Self::Swap { swap: (a, b) } => {
                let mut tmp = Node::constant(false);
                std::mem::swap(&mut tmp, node_at_mut(n, a)?);
                std::mem::swap(&mut tmp, node_at_mut(n, b)?);
                std::mem::swap(&mut tmp, node_at_mut(n, a)?);
            }
            Self::Rewrite {
                base,
                replace,
                fold,
            } => {
                let mut out = base.clone();

                for (from, to) in replace {
                    *node_at_mut(&mut out, to)? = node_at(n, from)?.clone();
                }
                for path in fold {
                    let folded = node_at_mut(&mut out, path)?;
                    // A constant subexpression with no value, such as `1/0`,
                    // stays unchanged. The expression has no value there, so
                    // the rule is still correct. `fold` folds the other
                    // subexpressions before it returns the error, so the
                    // error has no other information to keep.
                    let _ = crate::ast::fold(folded);
                    negate_negative_constants(folded);
                }

                *n = out;
            }
            Self::Set { set, value } => *node_at_mut(n, set)? = value.clone(),
            Self::Multi(v) => {
                for r in v.iter() {
                    r.apply(n)?;
                }
            }
        }
        Ok(())
    }
}

/// Describes metadata about a rule.
#[derive(Deserialize, Debug, Default, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct MetaSpec {
    #[serde(default)]
    pub is_simplify: bool,
    #[serde(default)]
    /// Indicates that the rule describes an equivalence that isn't
    /// necessarily a simplification, but might be a relevant form
    /// for algebraic transformations.
    pub alt_form: bool,
    /// Indicates that the rule also matches a node with its two operands in
    /// the other order. The operator of the rule must be commutative.
    #[serde(default)]
    pub commutative: bool,
}

/// Describes how a rule is specified in a rule file.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleSpec {
    #[serde(default)]
    pub meta: MetaSpec,

    #[serde(alias = "match")]
    pub predicate: PredSpec,

    #[serde(
        alias = "replace",
        alias = "actions",
        alias = "swap",
        alias = "rewrite"
    )]
    pub action: RuleActionSpec,

    #[serde(default)]
    pub tests: Vec<TestSpec>,

    /// Expressions that the predicate of the rule must not match.
    #[serde(default)]
    pub no_match: Vec<String>,
}

/// Describes the schema for a rule file.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RuleFileSpec {
    pub rules: Vec<RuleSpec>,
}

/// An error from [Rule::self_test]. The index is the position of the test
/// in its list.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SelfTestError {
    /// The predicate did not match the expression of a test.
    #[error("test {index}: the predicate did not match")]
    NoMatch { index: usize },
    /// The predicate matched, but the action failed.
    #[error("test {index}: the action failed")]
    Action {
        index: usize,
        #[source]
        source: ActionError,
    },
    /// The result of the rule is not the expected expression.
    #[error("test {index}: the result is `{got}`, not `{expected}`")]
    WrongResult {
        index: usize,
        got: Box<Node>,
        expected: Box<Node>,
    },
    /// The predicate matched an expression in the `no_match` list.
    #[error("no_match test {index}: the predicate matched")]
    UnexpectedMatch { index: usize },
}

/// An AST update rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    pub meta: MetaSpec,
    pred: Predicate,
    action: RuleActionSpec,
    tests: Vec<(Node, Node)>,
    no_match: Vec<Node>,
}

/// Returns the number of `±` operators in the expression.
fn plus_or_minus_count(n: &Node) -> usize {
    n.iter()
        .filter(|n| {
            n.as_binary()
                .is_some_and(|b| b.op() == BinaryOp::PlusOrMinus)
        })
        .count()
}

impl Rule {
    /// Applies the action to the node. Returns false and keeps the node if
    /// the result has more `±` operators than the node.
    fn apply_action(&self, n: &mut Node) -> Result<bool, ActionError> {
        // An expression with no `±` cannot get one from a copy.
        if !n.has_plus_or_minus() {
            self.action.apply(n)?;
            return Ok(true);
        }
        let mut result = n.clone();
        self.action.apply(&mut result)?;
        let copies_plus_or_minus = plus_or_minus_count(&result) > plus_or_minus_count(n);
        if !copies_plus_or_minus {
            *n = result;
        }
        Ok(!copies_plus_or_minus)
    }

    /// Applies the rule to the specified node. Returns true if the rule
    /// matched and the action was applied.
    ///
    /// # Errors
    ///
    /// Returns an [ActionError] if the rule matched but its action failed.
    ///
    /// A commutative rule that does not match the node also tries the node
    /// with its two operands in the other order. If that matches, the
    /// action applies to the node with the operands in the other order.
    ///
    /// The rule does not apply if the result has more `±` operators than
    /// the node. Each `±` chooses its sign independently, so a result with
    /// two copies of an operand that contains `±` has values that the node
    /// does not have.
    pub fn eval(&self, n: &mut Node) -> Result<bool, ActionError> {
        if self.pred.matches(n) {
            return self.apply_action(n);
        }
        if !self.meta.commutative {
            return Ok(false);
        }
        let Node::Binary(b) = n else {
            return Ok(false);
        };
        if !b.op().commutative() {
            return Ok(false);
        }

        // Exchange the two operands in the node. The exchange moves two
        // pointers, so a rule that does not match makes no copy of the node.
        std::mem::swap(&mut b.lhs, &mut b.rhs);
        if self.pred.matches(n) && self.apply_action(n)? {
            return Ok(true);
        }
        // The rule did not apply, and the node is still the binary node.
        // Put the operands back in their order.
        if let Node::Binary(b) = n {
            std::mem::swap(&mut b.lhs, &mut b.rhs);
        }
        Ok(false)
    }

    /// Returns the operation that the predicate of the rule requires of the
    /// node, or `None` if the predicate accepts each operation. The rule
    /// matches only a node that this operation matches, so a caller can
    /// skip the rule for each other node.
    ///
    /// ```
    /// # use minicas_core::rules::{Rule, RuleSpec};
    /// # use minicas_core::pred::PredicateOp;
    /// # use minicas_core::ast::UnaryOp;
    /// let rule: Rule = toml::de::from_str::<RuleSpec>(
    ///     "match.op = 'neg'\n\
    ///      match.lhs = {op = 'neg'}\n\
    ///      replace = {from = [0, 0], to = []}",
    /// )
    /// .unwrap()
    /// .try_into()
    /// .unwrap();
    /// assert_eq!(rule.op(), Some(PredicateOp::Unary(UnaryOp::Negate)));
    /// ```
    pub fn op(&self) -> Option<PredicateOp> {
        self.pred.op
    }

    /// Returns the tests of the rule. Each test is an expression and the
    /// expected result of one application of the rule.
    ///
    /// ```
    /// # use minicas_core::rules::{Rule, RuleSpec};
    /// # use minicas_core::ast::Node;
    /// let rule: Rule = toml::de::from_str::<RuleSpec>(
    ///     "match.op = 'neg'\n\
    ///      match.lhs = {op = 'neg'}\n\
    ///      replace = {from = [0, 0], to = []}\n\
    ///      tests = [{from = '--a', to = 'a'}]",
    /// )
    /// .unwrap()
    /// .try_into()
    /// .unwrap();
    /// assert_eq!(
    ///     rule.tests(),
    ///     &[(Node::try_from("--a").unwrap(), Node::try_from("a").unwrap())]
    /// );
    /// ```
    pub fn tests(&self) -> &[(Node, Node)] {
        &self.tests
    }

    /// Runs the tests of the rule. Each test applies the rule once to an
    /// expression and compares the result with the expected expression.
    /// Each `no_match` test checks that the predicate does not match the
    /// expression.
    ///
    /// # Errors
    ///
    /// Returns a [SelfTestError] for the first test that fails.
    ///
    /// ```
    /// # use minicas_core::rules::{Rule, RuleSpec, SelfTestError};
    /// let rule: Rule = toml::de::from_str::<RuleSpec>(
    ///     "match.op = 'neg'\n\
    ///      match.lhs = {op = 'neg'}\n\
    ///      replace = {from = [0, 0], to = []}\n\
    ///      tests = [{from = '--a', to = 'a'}]\n\
    ///      no_match = ['-a', '--a']",
    /// )
    /// .unwrap()
    /// .try_into()
    /// .unwrap();
    /// assert_eq!(rule.self_test(), Err(SelfTestError::UnexpectedMatch { index: 1 }));
    /// ```
    pub fn self_test(&self) -> Result<(), SelfTestError> {
        self.tests
            .iter()
            .enumerate()
            .try_for_each(|(index, (from, to))| {
                let mut n = from.clone();
                match self.eval(&mut n) {
                    Ok(true) if &n == to => Ok(()),
                    Ok(true) => Err(SelfTestError::WrongResult {
                        index,
                        got: Box::new(n),
                        expected: Box::new(to.clone()),
                    }),
                    Ok(false) => Err(SelfTestError::NoMatch { index }),
                    Err(source) => Err(SelfTestError::Action { index, source }),
                }
            })?;
        self.no_match.iter().enumerate().try_for_each(|(index, n)| {
            if self.pred.matches(n) {
                Err(SelfTestError::UnexpectedMatch { index })
            } else {
                Ok(())
            }
        })
    }
}

impl TryFrom<RuleSpec> for Rule {
    type Error = SpecError;

    fn try_from(s: RuleSpec) -> Result<Self, Self::Error> {
        let pred = Predicate::try_from(s.predicate).map_err(|e| e.in_field("match"))?;
        if s.meta.commutative
            && !matches!(pred.op, Some(PredicateOp::Binary(op)) if op.commutative())
        {
            return Err(SpecError::NotCommutative);
        }
        Ok(Self {
            meta: s.meta,
            pred,
            action: s.action,
            tests: s
                .tests
                .into_iter()
                .enumerate()
                .map(|(i, t)| {
                    <(Node, Node)>::try_from(t).map_err(|e| e.in_field(format!("tests.{i}")))
                })
                .collect::<Result<Vec<(Node, Node)>, SpecError>>()?,
            no_match: s
                .no_match
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    parse_spec_expression(e).map_err(|e| e.in_field(format!("no_match.{i}")))
                })
                .collect::<Result<Vec<Node>, SpecError>>()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::BinaryOp;
    use crate::pred::PredicateOp;
    use toml::de;

    #[test]
    fn parse_spec() {
        assert_eq!(
            de::from_str::<RuleSpec>(
                r#"
            match.op = '/'
			match.rhs = {const = '1'}

			replace.from = [0] # using the numerator (first lhs)
			replace.to = []    # overwrite self

			tests = [
			    {from = '12 / 1', to = '12'},
			]
            "#
            ),
            Ok(RuleSpec {
                meta: MetaSpec::default(),
                predicate: PredSpec {
                    op: Some("/".to_string()),
                    rhs: Some(Box::new(PredSpec {
                        const_val: Some("1".to_string()),
                        ..PredSpec::default()
                    })),
                    ..PredSpec::default()
                },
                action: RuleActionSpec::Replace {
                    from: vec![0],
                    to: vec![],
                },
                tests: vec![TestSpec {
                    from: "12 / 1".to_string(),
                    to: "12".to_string(),
                }],
                no_match: vec![],
            })
        );
    }

    #[test]
    fn convert_spec() {
        assert_eq!(
            de::from_str::<RuleSpec>(
                r#"
            match.op = '/'
			match.rhs = {const = '1'}

			replace.from = [0] # using the numerator (first lhs)
			replace.to = []    # overwrite self

			tests = [
			    {from = '12 / 1', to = '12'},
			]
            "#
            )
            .unwrap()
            .try_into(),
            Ok(Rule {
                meta: MetaSpec::default(),
                pred: Predicate {
                    op: Some(PredicateOp::Binary(BinaryOp::Div)),
                    children: vec![
                        None,
                        Some(Predicate {
                            const_value: Some(TyValue::from(1)),
                            ..Predicate::op(PredicateOp::Const)
                        })
                    ],
                    ..Predicate::default()
                },
                action: RuleActionSpec::Replace {
                    from: vec![0],
                    to: vec![],
                },
                tests: vec![(
                    Node::try_from("12 / 1").unwrap(),
                    Node::try_from("12").unwrap()
                ),],
                no_match: vec![],
            })
        );
    }

    #[test]
    fn apply_replace() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '/'
			match.rhs = {const = '1'}

			replace.from = [0] # using the numerator (first lhs)
			replace.to = []    # overwrite self
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();

        let mut ast = Node::try_from("12 / 1").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("12").unwrap());
    }

    #[test]
    fn apply_swap() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '*'
            match.lhs = {not_op = 'const'}
            match.rhs = {op = 'const'}

            action.swap = [[0], [1]]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();

        let mut ast = Node::try_from("x * 2").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("2x").unwrap());
    }

    #[test]
    fn apply_rewrite() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '-'
            match.lhs = {op = 'neg'}
            match.rhs = {not_op = 'neg'}

            [rewrite]
            base = "-(1 + 1)"
            replace = [
                [[0, 0], [0, 0]],
                [[1], [0, 1]],
            ]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();

        let mut ast = Node::try_from("-12 - 2").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("-(12 + 2)").unwrap());
    }

    #[test]
    fn apply_set() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = 'cmp'
            match.lhs = {op = '+'}
            match.equal = [{l = [0, 1], r = [1]}]
            actions = [
                {from = [0, 0], to = [0]},
                {set = [1], value = "0"},
            ]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();

        let mut ast = Node::try_from("x + c < c").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("x < 0").unwrap());
    }

    #[test]
    fn set_with_missing_path_fails() {
        let action = RuleActionSpec::Set {
            set: vec![3],
            value: Node::constant(0),
        };
        let mut ast = Node::try_from("x + 1").unwrap();
        assert_eq!(
            action.apply(&mut ast),
            Err(ActionError::NoNodeAtPath(vec![3]))
        );
    }

    #[test]
    fn set_with_text_that_is_not_an_expression_is_rejected() {
        assert!(
            de::from_str::<RuleSpec>(
                r#"
                match.op = '+'
                actions = [{set = [1], value = "1 +"}]
                "#,
            )
            .is_err()
        );
    }

    fn root_of_power_rule() -> Rule {
        de::from_str::<RuleSpec>(
            r#"
            match.op = 'root'
            match.lhs = {op = 'pow'}
            match.rhs = {not = {is = 'even'}}
            match.where = [{expr = '1 / 1', replace = [[[0, 1], [0]], [[1], [1]]], is = 'integer'}]
            [rewrite]
            base = "pow(1, 1 / 1)"
            replace = [[[0, 0], [0]], [[0, 1], [1, 0]], [[1], [1, 1]]]
            fold = [[1]]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap()
    }

    /// A rule that writes a difference of two squares as a product. The
    /// result has two copies of each operand.
    fn difference_of_squares_rule(commutative: bool) -> Rule {
        de::from_str::<RuleSpec>(&format!(
            r#"
            meta.commutative = {commutative}
            match.op = '{op}'
            match.lhs = {{op = 'pow', rhs = {{const = '2'}}}}
            match.rhs = {{op = 'pow', rhs = {{const = '3'}}}}
            [rewrite]
            base = "(1 - 1) * (1 + 1)"
            replace = [[[0, 0], [0, 0]], [[1, 0], [0, 1]], [[0, 0], [1, 0]], [[1, 0], [1, 1]]]
            "#,
            op = if commutative { "+" } else { "-" },
        ))
        .unwrap()
        .try_into()
        .unwrap()
    }

    #[test]
    fn rule_does_not_copy_an_operand_with_plus_or_minus() {
        let rule = difference_of_squares_rule(false);
        for text in ["pow(a ± b, 2) - pow(c, 3)", "pow(a, 2) - pow(|b ± c|, 3)"] {
            let mut ast = Node::try_from(text).unwrap();
            assert_eq!(rule.eval(&mut ast), Ok(false), "{text}");
            assert_eq!(ast, Node::try_from(text).unwrap());
        }

        let mut ast = Node::try_from("pow(a, 2) - pow(c, 3)").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("(a - c) * (a + c)").unwrap());
    }

    #[test]
    fn commutative_rule_does_not_copy_an_operand_with_plus_or_minus() {
        let rule = difference_of_squares_rule(true);
        let text = "pow(c, 3) + pow(a ± b, 2)";
        let mut ast = Node::try_from(text).unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(false));
        assert_eq!(ast, Node::try_from(text).unwrap());
    }

    #[test]
    fn rule_that_keeps_the_number_of_plus_or_minus_operators_applies() {
        // The rule moves the operand that contains `±` and does not copy it.
        let mut ast = Node::try_from("root(pow(x ± y, 6), 3)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("pow(x ± y, 2)").unwrap());
    }

    #[test]
    fn rule_with_condition_matches_only_where_the_condition_is_true() {
        let mut ast = Node::try_from("root(pow(x, 6), 3)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("pow(x, 2)").unwrap());

        // The exponent is not a multiple of the index.
        let mut ast = Node::try_from("root(pow(x, 4), 3)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(false));
        // The exponent is not a constant.
        let mut ast = Node::try_from("root(pow(x, n), 3)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(false));
        // The condition divides by zero.
        let mut ast = Node::try_from("root(pow(x, 4), 1 - 1)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(false));
    }

    #[test]
    fn rule_with_negated_predicate_does_not_match_the_inner_predicate() {
        let mut ast = Node::try_from("root(pow(x, 6), 2)").unwrap();
        assert_eq!(root_of_power_rule().eval(&mut ast), Ok(false));
        assert_eq!(ast, Node::try_from("root(pow(x, 6), 2)").unwrap());
    }

    #[test]
    fn condition_with_unknown_class_is_rejected() {
        let rule: Result<Rule, _> = de::from_str::<RuleSpec>(
            r#"
            match.op = 'root'
            match.where = [{expr = '1 / 1', is = 'prime'}]
            replace = {from = [0], to = []}
            "#,
        )
        .unwrap()
        .try_into();
        assert!(matches!(rule, Err(SpecError::Field { field, .. }) if field == "match"));
    }

    #[test]
    fn selftest() {
        let mut rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '/'
			match.rhs = {const = '1'}

			actions = [
                {from = [0], to = []},
            ]

			tests = [
			    {from = '12 / 1', to = '12'},
			]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();

        assert_eq!(rule.self_test(), Ok(()));

        // mess up the test result
        rule.tests[0].1 = Node::try_from("4x").unwrap();
        assert_eq!(
            rule.self_test(),
            Err(SelfTestError::WrongResult {
                index: 0,
                got: Box::new(Node::try_from("12").unwrap()),
                expected: Box::new(Node::try_from("4x").unwrap()),
            })
        );
    }

    fn commutative_rule() -> Rule {
        de::from_str::<RuleSpec>(
            r#"
            meta.commutative = true
            match.op = '+'
            match.rhs = {const = '0'}
            replace = {from = [0], to = []}
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap()
    }

    #[test]
    fn commutative_rule_matches_operands_in_written_order() {
        let mut ast = Node::try_from("x + 0").unwrap();
        assert_eq!(commutative_rule().eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("x").unwrap());
    }

    #[test]
    fn commutative_rule_matches_operands_in_other_order() {
        let mut ast = Node::try_from("0 + x").unwrap();
        assert_eq!(commutative_rule().eval(&mut ast), Ok(true));
        assert_eq!(ast, Node::try_from("x").unwrap());
    }

    #[test]
    fn commutative_rule_does_not_change_node_without_match() {
        let mut ast = Node::try_from("1 + x").unwrap();
        assert_eq!(commutative_rule().eval(&mut ast), Ok(false));
        assert_eq!(ast, Node::try_from("1 + x").unwrap());
    }

    #[test]
    fn rule_without_commutative_flag_matches_written_order_only() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '+'
            match.rhs = {const = '0'}
            replace = {from = [0], to = []}
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();
        let mut ast = Node::try_from("0 + x").unwrap();
        assert_eq!(rule.eval(&mut ast), Ok(false));
    }

    #[test]
    fn commutative_rule_needs_commutative_operator() {
        let rule: Result<Rule, _> = de::from_str::<RuleSpec>(
            r#"
            meta.commutative = true
            match.op = '-'
            replace = {from = [0], to = []}
            "#,
        )
        .unwrap()
        .try_into();
        assert_eq!(rule, Err(SpecError::NotCommutative));
    }

    #[test]
    fn selftest_no_match() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '/'
            match.rhs = {const = '1'}
            replace = {from = [0], to = []}
            no_match = ['12 / 2', 'x']
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();
        assert_eq!(rule.self_test(), Ok(()));

        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '/'
            match.rhs = {const = '1'}
            replace = {from = [0], to = []}
            no_match = ['12 / 2', 'x / 1']
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();
        assert_eq!(
            rule.self_test(),
            Err(SelfTestError::UnexpectedMatch { index: 1 })
        );
    }

    #[test]
    fn selftest_reports_missing_match() {
        let rule: Rule = de::from_str::<RuleSpec>(
            r#"
            match.op = '/'
            match.rhs = {const = '1'}
            replace = {from = [0], to = []}
            tests = [{from = '12 / 1', to = '12'}, {from = 'x', to = 'x'}]
            "#,
        )
        .unwrap()
        .try_into()
        .unwrap();
        assert_eq!(rule.self_test(), Err(SelfTestError::NoMatch { index: 1 }));
    }

    #[test]
    fn fold_writes_negative_constant_as_negation() {
        let action = RuleActionSpec::Rewrite {
            base: Node::try_from("(2 - 5) * x").unwrap(),
            replace: vec![],
            fold: vec![vec![0]],
        };
        let mut ast = Node::try_from("y").unwrap();
        assert_eq!(action.apply(&mut ast), Ok(()));
        assert_eq!(ast, Node::try_from("-3 * x").unwrap());
    }

    #[test]
    fn fold_keeps_positive_constant() {
        let action = RuleActionSpec::Rewrite {
            base: Node::try_from("(2 + 5) * x").unwrap(),
            replace: vec![],
            fold: vec![vec![0]],
        };
        let mut ast = Node::try_from("y").unwrap();
        assert_eq!(action.apply(&mut ast), Ok(()));
        assert_eq!(ast, Node::try_from("7x").unwrap());
    }

    #[test]
    fn action_with_missing_path_fails() {
        let action = RuleActionSpec::Replace {
            from: vec![5],
            to: vec![],
        };
        let mut ast = Node::try_from("x + 1").unwrap();
        assert_eq!(
            action.apply(&mut ast),
            Err(ActionError::NoNodeAtPath(vec![5]))
        );
    }

    #[test]
    fn fold_keeps_constant_subexpression_with_no_value() {
        let action = RuleActionSpec::Rewrite {
            base: Node::try_from("(1 / 0) * (2 + 3)").unwrap(),
            replace: vec![],
            fold: vec![vec![]],
        };
        let mut ast = Node::try_from("x").unwrap();
        assert_eq!(action.apply(&mut ast), Ok(()));
        assert_eq!(ast, Node::try_from("(1 / 0) * 5").unwrap());
    }
}

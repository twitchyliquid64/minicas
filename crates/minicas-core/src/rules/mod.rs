//! Defines the syntax and processing for the rules engine: used by the `minicas_crs` crate.

use crate::TyValue;
use crate::ast::{AstNode, Const, EvalError, Node, NodeInner, Unary};
use crate::pred::{Predicate, PredicateOp};
use serde::{Deserialize, Deserializer};

mod pred_spec;
pub use pred_spec::{PredSpec, ValueClassNames};

/// Describes a rule test, which consists of the expected AST
/// before and after applying a rule.
#[derive(Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct TestSpec {
    pub from: String,
    pub to: String,
}

impl TryFrom<TestSpec> for (Node, Node) {
    type Error = String;

    fn try_from(s: TestSpec) -> Result<Self, Self::Error> {
        Ok((s.from.as_str().try_into()?, s.to.as_str().try_into()?))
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
        /// See [AstNode::get] for more details on indexing.
        from: Vec<usize>,
        /// The indexing sequence the node should be written to.
        ///
        /// See [AstNode::get] for more details on indexing.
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
    /// Perform multiple actions in order.
    Multi(Vec<Self>),
}

/// An error from applying a rule action to a node.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ActionError {
    /// The node has no descendant at the path. The path is a list of
    /// operand indices, as [AstNode::get] uses.
    #[error("no node at path {0:?}")]
    NoNodeAtPath(Vec<usize>),
    /// Constant folding of the node at the path failed.
    #[error("constant folding failed at path {path:?}")]
    Fold {
        path: Vec<usize>,
        #[source]
        source: EvalError,
    },
}

/// Returns the descendant of `n` at `path`.
fn node_at<'a, N: AstNode>(n: &'a N, path: &[usize]) -> Result<&'a NodeInner, ActionError> {
    n.get(path.iter().copied())
        .ok_or_else(|| ActionError::NoNodeAtPath(path.to_vec()))
}

/// Returns the descendant of `n` at `path`, as a mutable reference.
fn node_at_mut<'a, N: AstNode>(
    n: &'a mut N,
    path: &[usize],
) -> Result<&'a mut NodeInner, ActionError> {
    n.get_mut(path.iter().copied())
        .ok_or_else(|| ActionError::NoNodeAtPath(path.to_vec()))
}

/// Writes each negative constant in `n` as the negation of a positive
/// constant. The parser gives this form for a negative number, so the result
/// of a rule can be equal to a parsed expression.
fn negate_negative_constants(n: &mut NodeInner) {
    use num::Signed;
    n.walk_mut(true, &mut |n| {
        let positive = match n.as_const().map(Const::value) {
            Some(TyValue::Rational(r)) if r.is_negative() => Some(-r),
            _ => None,
        };
        if let Some(positive) = positive {
            *n = NodeInner::Unary(Unary::negate(NodeInner::new_const(positive)));
        }
        true
    });
}

impl RuleActionSpec {
    /// Applies the action to the given node.
    ///
    /// # Errors
    ///
    /// Returns [ActionError::NoNodeAtPath] if a path in the action does not
    /// name a node, and [ActionError::Fold] if constant folding fails. The
    /// node can be partly changed when an error occurs.
    pub fn apply<N: AstNode + From<Node>>(&self, n: &mut N) -> Result<(), ActionError> {
        match self {
            Self::Replace { from, to } => {
                let from = node_at(n, from)?.clone();
                *node_at_mut(n, to)? = from;
            }
            Self::Swap { swap: (a, b) } => {
                let mut tmp = NodeInner::new_const(false);
                std::mem::swap(&mut tmp, node_at_mut(n, a)?);
                std::mem::swap(&mut tmp, node_at_mut(n, b)?);
                std::mem::swap(&mut tmp, node_at_mut(n, a)?);
            }
            Self::Rewrite {
                base,
                replace,
                fold,
            } => {
                let mut out: N = N::from(base.clone());

                for (from, to) in replace {
                    *node_at_mut(&mut out, to)? = node_at(n, from)?.clone();
                }
                for path in fold {
                    let folded = node_at_mut(&mut out, path)?;
                    crate::ast::fold(folded).map_err(|source| ActionError::Fold {
                        path: path.clone(),
                        source,
                    })?;
                    negate_negative_constants(folded);
                }

                *n = out;
            }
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

impl Rule {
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
    pub fn eval<N: AstNode + From<Node>>(&self, n: &mut N) -> Result<bool, ActionError> {
        if self.pred.matches(n) {
            self.action.apply(n)?;
            return Ok(true);
        }
        let swappable = self.meta.commutative
            && n.as_inner()
                .as_binary()
                .is_some_and(|b| b.op().commutative());
        if !swappable {
            return Ok(false);
        }

        let mut swapped = n.clone();
        RuleActionSpec::Swap {
            swap: (vec![0], vec![1]),
        }
        .apply(&mut swapped)?;
        if self.pred.matches(&swapped) {
            self.action.apply(&mut swapped)?;
            *n = swapped;
            Ok(true)
        } else {
            Ok(false)
        }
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
    type Error = String;

    fn try_from(s: RuleSpec) -> Result<Self, Self::Error> {
        let pred: Predicate = s.predicate.try_into()?;
        if s.meta.commutative
            && !matches!(pred.op, Some(PredicateOp::Binary(op)) if op.commutative())
        {
            return Err("a commutative rule must match a commutative operator".into());
        }
        Ok(Self {
            meta: s.meta,
            pred,
            action: s.action,
            tests: s
                .tests
                .into_iter()
                .map(<TestSpec as TryInto<(Node, Node)>>::try_into)
                .collect::<Result<Vec<(Node, Node)>, String>>()?,
            no_match: s
                .no_match
                .iter()
                .map(|e| Node::try_from(e.as_str()))
                .collect::<Result<Vec<Node>, String>>()?,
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
        assert_eq!(
            rule,
            Err("a commutative rule must match a commutative operator".to_string())
        );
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
    fn action_fold_error_keeps_source() {
        use std::error::Error;

        let action = RuleActionSpec::Rewrite {
            base: Node::try_from("1 / 0").unwrap(),
            replace: vec![],
            fold: vec![vec![]],
        };
        let mut ast = Node::try_from("x").unwrap();
        let err = action.apply(&mut ast).unwrap_err();
        assert_eq!(
            err,
            ActionError::Fold {
                path: vec![],
                source: EvalError::DivByZero,
            }
        );
        assert_eq!(err.to_string(), "constant folding failed at path []");
        assert_eq!(
            err.source().map(ToString::to_string),
            Some("division by zero".to_string())
        );
    }
}

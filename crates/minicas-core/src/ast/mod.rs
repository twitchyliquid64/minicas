//! AST types for representing a math formula.
use crate::ty::{Ty, TyValue};
use std::borrow::Borrow;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::hash::{BuildHasher, Hash};
use std::iter::once;

mod node_const;
pub use node_const::Const;
mod node_binary;
pub use node_binary::{Binary, BinaryOp, CmpOp};
mod node_unary;
pub use node_unary::{Unary, UnaryOp};
mod node_variable;
pub use node_variable::Var;
mod node_piecewise;
pub use node_piecewise::Piecewise;
mod node_embed;
pub use node_embed::{Embed, EmbedError};

/// An iterator over the values of an expression, as [Node::eval] returns it.
pub type EvalIter<'a> = Box<dyn Iterator<Item = Result<TyValue, EvalError>> + 'a>;

/// An iterator over the intervals of an expression, as
/// [Node::eval_interval] returns it. Each item is a pair of a lower bound
/// and an upper bound.
pub type IntervalIter<'a> = Box<dyn Iterator<Item = Result<(TyValue, TyValue), EvalError>> + 'a>;

mod parse;

mod collect;
mod equal;
pub(crate) use equal::same_up_to_order;
mod expand;
pub use expand::{ExpandLimits, cancel_by_expansion, expand};
mod factor;
pub use factor::factor_common_factors;
mod prune;
pub use collect::{
    Coefficients, Side, Sign, collect_like_terms, collect_like_terms_with, product_factors,
    sum_terms,
};
pub use prune::prune_piecewise;
mod fold;
mod print;
pub use fold::{FoldError, fold};
mod typecheck;
pub use typecheck::{TypeError, typecheck};
mod rearrange;
pub use rearrange::{RaiseError, make_subject};
mod trace;
pub use trace::{NodeId, NodeIndex, Observation, Trace};

/// Errors that can occur when evaluating an AST.
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum EvalError {
    /// The expression divides by zero.
    #[error("division by zero")]
    DivByZero,
    /// An operation that needs an integer got a value that is not an integer.
    #[error("the value is not an integer")]
    NonInteger,
    /// An operation got operands of types that it does not accept. The
    /// vector holds the types of the operands.
    #[error("the operation does not accept operands of type {}", crate::ty::ty_list(.0))]
    UnexpectedType(Vec<Ty>),
    /// The context has no value for the variable.
    #[error("unknown variable `{0}`")]
    UnknownIdent(String),
    /// The expression has more than one value, for example because it
    /// contains `±`, but the operation needs exactly one value.
    #[error("the expression has more than one value")]
    Multiple,
    /// An interval has no lower bound or no upper bound.
    #[error("the interval is unbounded")]
    UnboundedInterval,
    /// A condition is true for part of an interval and false for the rest.
    #[error("the condition is true for only part of the interval")]
    IndeterminatePredicate,
    /// The expression has no real value, for example an even root of a
    /// negative number.
    #[error("the expression has no real value")]
    NoRealValue,
    /// A value is too large to represent.
    #[error("the value is too large to represent")]
    Overflow,
    /// The operation has no interval evaluation for its operands, for
    /// example a power with an exponent that is not a constant integer.
    #[error("the operation has no interval evaluation for these operands")]
    UnsupportedInterval,
}

/// An error when text cannot be parsed as an expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum ParseError {
    /// The text does not start with an expression. The string is the message
    /// of the parser.
    #[error("the text is not an expression: {0}")]
    Syntax(String),
    /// The text has more input after the end of the expression. The string
    /// is that input.
    #[error("unexpected input after the expression: `{0}`")]
    TrailingInput(String),
    /// The expression has an operator that is not known.
    #[error("unknown operator `{0}`")]
    UnknownOperator(String),
    /// A number in the text has no value.
    #[error("invalid number `{0}`")]
    InvalidNumber(String),
    /// The variant names of an embedding are not an enumeration type.
    #[error("invalid embedding: {0}")]
    Enum(#[from] crate::EnumTyError),
    /// The entries of an embedding have different types.
    #[error("invalid embedding: {0}")]
    Embed(#[from] EmbedError),
}

/// The values of the variables for an evaluation.
///
/// Slices, arrays and vectors of `(name, value)` pairs, and maps from names
/// to values, implement this trait. `()` gives no variables.
///
/// ```
/// # use std::collections::HashMap;
/// # use minicas_core::{TyValue, ast::Node};
/// let n: Node = "x + y".parse().unwrap();
/// assert_eq!(n.finite_eval(&[("x", 1.into()), ("y", 2.into())]), Ok(3.into()));
/// let ctx = HashMap::from([("x".to_string(), TyValue::from(1)), ("y".to_string(), 2.into())]);
/// assert_eq!(n.finite_eval(&ctx), Ok(3.into()));
/// ```
pub trait EvalContext {
    /// Returns the value of the variable, or `None` if the context has no
    /// value for it.
    fn resolve_var(&self, id: &str) -> Option<&TyValue>;
}

/// The intervals of the variables for an interval evaluation. Each interval
/// is a pair of a lower bound and an upper bound.
///
/// Slices, arrays and vectors of `(name, (lower, upper))` pairs, and maps
/// from names to intervals, implement this trait. `()` gives no variables.
pub trait EvalContextInterval {
    /// Returns the interval of the variable, or `None` if the context has
    /// no interval for it.
    fn resolve_var(&self, id: &str) -> Option<(&TyValue, &TyValue)>;
}

impl EvalContext for () {
    fn resolve_var(&self, _id: &str) -> Option<&TyValue> {
        None
    }
}

impl EvalContextInterval for () {
    fn resolve_var(&self, _id: &str) -> Option<(&TyValue, &TyValue)> {
        None
    }
}

impl<S: AsRef<str>> EvalContext for [(S, TyValue)] {
    fn resolve_var(&self, id: &str) -> Option<&TyValue> {
        self.iter()
            .find(|(ident, _)| ident.as_ref() == id)
            .map(|(_, value)| value)
    }
}

impl<S: AsRef<str>> EvalContextInterval for [(S, (TyValue, TyValue))] {
    fn resolve_var(&self, id: &str) -> Option<(&TyValue, &TyValue)> {
        self.iter()
            .find(|(ident, _)| ident.as_ref() == id)
            .map(|(_, (lower, upper))| (lower, upper))
    }
}

/// Implements the context traits for a type that dereferences to a slice of
/// pairs.
macro_rules! context_as_slice {
    ($($t:ty $(, const $n:ident)?);*) => {$(
        impl<S: AsRef<str> $(, const $n: usize)?> EvalContext for $t {
            fn resolve_var(&self, id: &str) -> Option<&TyValue> {
                EvalContext::resolve_var(&self[..], id)
            }
        }
    )*};
}
context_as_slice!(Vec<(S, TyValue)>; [(S, TyValue); N], const N);

/// Implements the interval context trait for a type that dereferences to a
/// slice of pairs.
macro_rules! interval_context_as_slice {
    ($($t:ty $(, const $n:ident)?);*) => {$(
        impl<S: AsRef<str> $(, const $n: usize)?> EvalContextInterval for $t {
            fn resolve_var(&self, id: &str) -> Option<(&TyValue, &TyValue)> {
                EvalContextInterval::resolve_var(&self[..], id)
            }
        }
    )*};
}
interval_context_as_slice!(
    Vec<(S, (TyValue, TyValue))>;
    [(S, (TyValue, TyValue)); N], const N
);

impl<K: Borrow<str> + Hash + Eq, H: BuildHasher> EvalContext for HashMap<K, TyValue, H> {
    fn resolve_var(&self, id: &str) -> Option<&TyValue> {
        self.get(id)
    }
}

impl<K: Borrow<str> + Ord> EvalContext for BTreeMap<K, TyValue> {
    fn resolve_var(&self, id: &str) -> Option<&TyValue> {
        self.get(id)
    }
}

impl<K: Borrow<str> + Hash + Eq, H: BuildHasher> EvalContextInterval
    for HashMap<K, (TyValue, TyValue), H>
{
    fn resolve_var(&self, id: &str) -> Option<(&TyValue, &TyValue)> {
        self.get(id).map(|(lower, upper)| (lower, upper))
    }
}

impl<K: Borrow<str> + Ord> EvalContextInterval for BTreeMap<K, (TyValue, TyValue)> {
    fn resolve_var(&self, id: &str) -> Option<(&TyValue, &TyValue)> {
        self.get(id).map(|(lower, upper)| (lower, upper))
    }
}

impl<'a> TryFrom<parse::ParseNode<'a>> for Node {
    type Error = ParseError;

    fn try_from(n: parse::ParseNode<'a>) -> Result<Self, Self::Error> {
        use parse::ParseNode;
        let convert = |n: Box<ParseNode<'a>>| Node::try_from(*n);
        match n {
            ParseNode::Bool(b) => Ok(Node::constant(b)),
            ParseNode::Int(digits) => integer(digits).map(Node::constant),
            ParseNode::Decimal(major, minor) => decimal(major, minor).map(Node::constant),
            ParseNode::Ident(i) => Ok(Node::var(i)),
            ParseNode::IdentWithCoefficient(coefficient, i) => {
                Ok(Binary::mul(Node::constant(integer(coefficient)?), Node::var(i)).into())
            }
            ParseNode::Abs(operand) => Ok(Unary::abs(convert(operand)?).into()),
            ParseNode::Sin(operand) => Ok(Unary::sin(convert(operand)?).into()),
            ParseNode::Cos(operand) => Ok(Unary::cos(convert(operand)?).into()),
            ParseNode::Unary { op: "-", operand } => Ok(-convert(operand)?),
            ParseNode::Unary { op, .. } => Err(ParseError::UnknownOperator(op.to_string())),
            ParseNode::Root(operand, index) => {
                Ok(Binary::root(convert(operand)?, convert(index)?).into())
            }
            ParseNode::Pow(l, r) => Ok(Binary::pow(convert(l)?, convert(r)?).into()),
            ParseNode::Min(l, r) => Ok(Binary::min(convert(l)?, convert(r)?).into()),
            ParseNode::Max(l, r) => Ok(Binary::max(convert(l)?, convert(r)?).into()),
            ParseNode::Rem(l, r) => Ok(Binary::rem(convert(l)?, convert(r)?).into()),
            ParseNode::Binary { op, lhs, rhs } => {
                let op = match op {
                    "-" => BinaryOp::Sub,
                    "+" => BinaryOp::Add,
                    "±" => BinaryOp::PlusOrMinus,
                    "*" => BinaryOp::Mul,
                    "/" => BinaryOp::Div,
                    "==" => BinaryOp::Cmp(CmpOp::Equals),
                    "<" => BinaryOp::Cmp(CmpOp::LessThan(false)),
                    "<=" => BinaryOp::Cmp(CmpOp::LessThan(true)),
                    ">" => BinaryOp::Cmp(CmpOp::GreaterThan(false)),
                    ">=" => BinaryOp::Cmp(CmpOp::GreaterThan(true)),
                    _ => return Err(ParseError::UnknownOperator(op.to_string())),
                };
                Ok(Binary::new(op, convert(lhs)?, convert(rhs)?).into())
            }
            ParseNode::Piecewise { arms, otherwise } => Ok(Piecewise::new(
                arms.into_iter()
                    .map(|(body, condition)| Ok((convert(body)?, convert(condition)?)))
                    .collect::<Result<Vec<_>, ParseError>>()?,
                convert(otherwise)?,
            )
            .into()),
            ParseNode::Embed { selector, entries } => {
                let (names, entries): (Vec<&str>, Vec<ParseNode<'a>>) = entries.into_iter().unzip();
                let entries = entries
                    .into_iter()
                    .map(Node::try_from)
                    .collect::<Result<Vec<_>, ParseError>>()?;
                Ok(Embed::new(selector, crate::EnumTy::new(names)?, entries)?.into())
            }
        }
    }
}

impl<'a> TryFrom<&'a str> for Node {
    type Error = ParseError;

    fn try_from(s: &'a str) -> Result<Self, Self::Error> {
        match parse::parse(s) {
            Ok((rest, pn)) if rest.trim().is_empty() => Node::try_from(pn),
            // The parser stops at the first input that it cannot read. Text
            // after that point is an error, not an expression to ignore.
            Ok((rest, _)) => Err(ParseError::TrailingInput(rest.trim().to_string())),
            Err(e) => Err(ParseError::Syntax(e.to_string())),
        }
    }
}

/// Parses an expression. See [ParseError] for the failure cases.
///
/// ```
/// # use minicas_core::ast::Node;
/// let n: Node = "2x + 1".parse().unwrap();
/// assert_eq!(n, 2 * Node::var("x") + 1);
/// ```
impl std::str::FromStr for Node {
    type Err = ParseError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Node::try_from(s)
    }
}

/// Returns the exact value of an integer from its decimal digits. The
/// integer can have any number of digits.
fn integer(digits: &str) -> Result<TyValue, ParseError> {
    digits
        .parse::<num::BigInt>()
        .map(|i| TyValue::Rational(num::BigRational::from_integer(i)))
        .map_err(|_| ParseError::InvalidNumber(digits.to_string()))
}

/// Returns the exact value of a decimal number from the digits before and
/// after the point.
fn decimal(major: &str, minor: &str) -> Result<TyValue, ParseError> {
    let digits: num::BigInt = format!("{major}{minor}")
        .parse()
        .map_err(|_| ParseError::InvalidNumber(format!("{major}.{minor}")))?;
    let scale = num::BigInt::from(10).pow(
        u32::try_from(minor.len())
            .map_err(|_| ParseError::InvalidNumber(format!("{major}.{minor}")))?,
    );
    Ok(TyValue::Rational(num::BigRational::new(digits, scale)))
}

/// An expression. Each node is a constant, a variable, an operation, a
/// piecewise function or an embedding. The subexpressions of an operation
/// are nodes.
///
/// Parse a node from text with [str::parse] or [Node::try_from], or build it
/// with [Node::var], [Node::constant] and the arithmetic operators.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Node {
    /// Some constant value, like a coefficient or offset.
    Const(Const),
    /// An operation which takes a single operand.
    Unary(Unary),
    /// An operation which takes two operands.
    Binary(Binary),
    /// Some unknown value.
    Var(Var),
    /// A piecewise function.
    Piecewise(Piecewise),
    /// A table with one entry for each variant of an enumeration. A
    /// variable selects the entry.
    Embed(Embed),
}

impl Node {
    /// Returns a constant with the value.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// assert_eq!(Node::constant(3), "3".parse().unwrap());
    /// ```
    pub fn constant<V: Into<TyValue>>(v: V) -> Self {
        Self::Const(Const::new(v.into()))
    }
    /// Returns a variable with the identifier and no type.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let x = Node::var("x");
    /// assert_eq!(x * 2 + 1, "x * 2 + 1".parse().unwrap());
    /// ```
    pub fn var<S: Into<String>>(ident: S) -> Self {
        Self::Var(Var::new_untyped(ident))
    }

    /// Returns true if the expression contains a `±` operator. Two equal
    /// expressions with a `±` do not have the same value: each `±` chooses
    /// its sign independently, so `(1 ± 1) - (1 ± 1)` has the values -2, 0
    /// and 2.
    pub(crate) fn has_plus_or_minus(&self) -> bool {
        matches!(self, Node::Binary(b) if b.op == BinaryOp::PlusOrMinus)
            || self.child_indices().any(|index| {
                self.child(index)
                    .is_some_and(|child| child.has_plus_or_minus())
            })
    }

    /// Returns a ref to the inner [Const] if this node is that variant.
    pub fn as_const(&self) -> Option<&Const> {
        match self {
            Self::Const(c) => Some(c),
            _ => None,
        }
    }
    /// Returns a ref to the inner [Unary] if this node is that variant.
    pub fn as_unary(&self) -> Option<&Unary> {
        match self {
            Self::Unary(c) => Some(c),
            _ => None,
        }
    }
    /// Returns a ref to the inner [Binary] if this node is that variant.
    pub fn as_binary(&self) -> Option<&Binary> {
        match self {
            Self::Binary(b) => Some(b),
            _ => None,
        }
    }
    /// Returns a ref to the inner [Var] if this node is that variant.
    pub fn as_var(&self) -> Option<&Var> {
        match self {
            Self::Var(b) => Some(b),
            _ => None,
        }
    }

    /// Returns a ref to the inner [Embed] if this node is that variant.
    pub fn as_embed(&self) -> Option<&Embed> {
        match self {
            Self::Embed(e) => Some(e),
            _ => None,
        }
    }

    /// Returns an iterator over each use of a variable in the expression,
    /// in pre-order. The selector of an embedding is a use of a variable.
    /// It comes before the variables of the entries. A variable that the
    /// expression uses two times occurs two times.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x + a[Yes: y, No: 2] * x".parse().unwrap();
    /// let names: Vec<&str> = n.variables().map(|v| v.ident()).collect();
    /// assert_eq!(names, vec!["x", "a", "y", "x"]);
    /// ```
    pub fn variables(&self) -> impl Iterator<Item = &Var> {
        self.iter().filter_map(|n| match n {
            Self::Var(v) => Some(v),
            Self::Embed(e) => Some(e.selector()),
            _ => None,
        })
    }

    /// Returns the text of the expression. The text has parentheses if the
    /// binding power of the node is less than `min_power`. See
    /// [Node::binding_power]. Give `None` for text with no outer
    /// parentheses.
    pub(crate) fn pretty_str(&self, min_power: Option<usize>) -> String {
        match self {
            Self::Const(c) => print::parenthesize(c.to_string(), self.binding_power(), min_power),
            Self::Unary(u) => u.pretty_str(min_power),
            Self::Binary(b) => b.pretty_str(min_power),
            Self::Var(v) => format!("{}", v),
            Self::Piecewise(p) => format!("{}", p),
            Self::Embed(e) => format!("{}", e),
        }
    }

    /// Returns the binding power of the node when it is printed. A node with
    /// a higher binding power binds more tightly. An operand needs
    /// parentheses if its binding power is less than the binding power of
    /// its position.
    pub(crate) fn binding_power(&self) -> usize {
        use num::Signed;
        match self {
            Self::Const(c) => match c.value() {
                // A negative number prints with a minus sign.
                TyValue::Rational(r) if r.is_negative() => print::NEGATION,
                // A fraction prints as a quotient.
                TyValue::Rational(r) if !r.is_integer() => print::PRODUCT,
                _ => print::ATOM,
            },
            Self::Unary(u) => u.binding_power(),
            Self::Binary(b) => b.binding_power(),
            Self::Var(_) | Self::Piecewise(_) | Self::Embed(_) => print::ATOM,
        }
    }
}

/// The order in which [Node::walk_mut] visits the nodes of an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Order {
    /// Visit each node before its subexpressions. The walk visits the
    /// subexpressions that the function leaves in the node.
    Pre,
    /// Visit each node after its subexpressions.
    Post,
}

impl Node {
    /// Returns the type of the value of the expression, or `None` if the
    /// type is not known.
    ///
    /// ```
    /// # use minicas_core::{Ty, ast::Node};
    /// let n: Node = "x < 3".parse().unwrap();
    /// assert_eq!(n.returns(), Some(Ty::Bool));
    /// ```
    pub fn returns(&self) -> Option<Ty> {
        match self {
            Self::Const(c) => Some(c.returns()),
            Self::Unary(u) => u.returns(),
            Self::Binary(b) => b.returns(),
            Self::Var(v) => v.returns(),
            Self::Piecewise(p) => p.returns(),
            Self::Embed(e) => e.returns(),
        }
    }

    /// Returns the value of the expression. The context gives the values of
    /// the variables.
    ///
    /// # Errors
    ///
    /// Returns an [EvalError] if the expression has no value, has more than
    /// one value, or contains a variable that the context does not give.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x * 2 + y".parse().unwrap();
    /// assert_eq!(n.finite_eval(&[("x", 3.into()), ("y", 1.into())]), Ok(7.into()));
    /// ```
    pub fn finite_eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<TyValue, EvalError> {
        match self {
            Self::Const(c) => Ok(c.value().clone()),
            Self::Unary(u) => u.finite_eval(ctx),
            Self::Binary(b) => b.finite_eval(ctx),
            Self::Piecewise(p) => p.finite_eval(ctx),
            Self::Embed(e) => e.finite_eval(ctx),
            Self::Var(v) => match ctx.resolve_var(v.ident()) {
                Some(v) => Ok(v.clone()),
                None => Err(EvalError::UnknownIdent(v.ident().to_string())),
            },
        }
    }

    /// Returns an iterator over each value of the expression. An expression
    /// with `±` can have more than one value.
    ///
    /// # Errors
    ///
    /// Returns an [EvalError] if the context does not give a variable of the
    /// expression. Each item of the iterator is an error if that value of the
    /// expression does not exist.
    ///
    /// ```
    /// # use minicas_core::{TyValue, ast::Node};
    /// let n: Node = "x ± 1".parse().unwrap();
    /// let values: Result<Vec<TyValue>, _> = n.eval(&[("x", 3.into())]).unwrap().collect();
    /// assert_eq!(values, Ok(vec![4.into(), 2.into()]));
    /// ```
    pub fn eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<EvalIter<'_>, EvalError> {
        match self {
            Self::Const(c) => Ok(Box::new(once(Ok(c.value().clone())))),
            Self::Unary(u) => u.eval(ctx),
            Self::Binary(b) => b.eval(ctx),
            Self::Piecewise(p) => p.eval(ctx),
            Self::Embed(e) => e.eval(ctx),
            Self::Var(v) => match ctx.resolve_var(v.ident()) {
                Some(v) => Ok(Box::new(once(Ok(v.clone())))),
                None => Err(EvalError::UnknownIdent(v.ident().to_string())),
            },
        }
    }

    /// Returns an iterator over the intervals of the expression. The context
    /// gives an interval for each variable. Each interval is a pair of a
    /// lower bound and an upper bound.
    ///
    /// # Errors
    ///
    /// Returns an [EvalError] if the context does not give a variable of the
    /// expression. Each item of the iterator is an error if that interval
    /// does not exist.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x - 2y".parse().unwrap();
    /// let ctx = [("x", (1.into(), 2.into())), ("y", (5.into(), 6.into()))];
    /// let intervals: Result<Vec<_>, _> = n.eval_interval(&ctx).unwrap().collect();
    /// assert_eq!(intervals, Ok(vec![((-11).into(), (-8).into())]));
    /// ```
    pub fn eval_interval<C: EvalContextInterval + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<IntervalIter<'_>, EvalError> {
        match self {
            Self::Const(c) => Ok(Box::new(once(Ok((c.value().clone(), c.value().clone()))))),
            Self::Unary(u) => u.eval_interval(ctx),
            Self::Binary(b) => b.eval_interval(ctx),
            Self::Piecewise(p) => p.eval_interval(ctx),
            Self::Embed(e) => e.eval_interval(ctx),
            Self::Var(v) => match ctx.resolve_var(v.ident()) {
                Some((v_min, v_max)) => Ok(Box::new(once(Ok((v_min.clone(), v_max.clone()))))),
                None => Err(EvalError::UnknownIdent(v.ident().to_string())),
            },
        }
    }

    /// Returns an iterator over the node and each of its subexpressions, in
    /// pre-order.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x + y * 2".parse().unwrap();
    /// let vars: Vec<&str> = n.iter().filter_map(|n| n.as_var()).map(|v| v.ident()).collect();
    /// assert_eq!(vars, vec!["x", "y"]);
    /// ```
    pub fn iter(&self) -> impl Iterator<Item = &Node> {
        let mut stack = vec![self];
        std::iter::from_fn(move || {
            let n = stack.pop()?;
            stack.extend(n.child_indices().rev().filter_map(|index| n.child(index)));
            Some(n)
        })
    }

    /// Calls `f` on the node and on each of its subexpressions, in the
    /// given order. The function can change each node.
    ///
    /// ```
    /// # use minicas_core::ast::{Node, Order};
    /// let mut n: Node = "x + y".parse().unwrap();
    /// n.walk_mut(Order::Post, &mut |n| {
    ///     if n.as_var().is_some() {
    ///         *n = Node::constant(1);
    ///     }
    /// });
    /// assert_eq!(n, "1 + 1".parse().unwrap());
    /// ```
    pub fn walk_mut(&mut self, order: Order, f: &mut impl FnMut(&mut Node)) {
        if order == Order::Pre {
            f(self);
        }
        // Go to each direct subexpression by its index. `children_mut`
        // allocates an iterator for each node.
        self.child_indices().for_each(|index| {
            if let Some(child) = self.child_mut(index) {
                child.walk_mut(order, f);
            }
        });
        if order == Order::Post {
            f(self);
        }
    }

    /// Returns an iterator over the direct subexpressions of the node, in
    /// the order of their path indices. The subexpressions of a piecewise
    /// function are the body and the condition of each branch, then the
    /// otherwise value. The subexpressions of an embedding are its
    /// entries, in the order of the enumeration type. The selector of an
    /// embedding is not a subexpression.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x + 2".parse().unwrap();
    /// let children: Vec<String> = n.children().map(|c| c.to_string()).collect();
    /// assert_eq!(children, vec!["x", "2"]);
    /// ```
    pub fn children(&self) -> Box<dyn Iterator<Item = &Node> + '_> {
        match self {
            Self::Const(_) | Self::Var(_) => Box::new(std::iter::empty()),
            Self::Unary(u) => Box::new(once(u.operand())),
            Self::Binary(b) => Box::new([b.lhs(), b.rhs()].into_iter()),
            Self::Piecewise(p) => Box::new(
                p.iter_branches()
                    .flat_map(|(body, condition)| [body, condition])
                    .chain(once(p.else_branch())),
            ),
            Self::Embed(e) => Box::new(e.entries.iter()),
        }
    }

    /// Returns an iterator over the direct subexpressions of the node, in
    /// the same order as [Node::children]. The subexpressions can
    /// change.
    pub fn children_mut(&mut self) -> Box<dyn Iterator<Item = &mut Node> + '_> {
        match self {
            Self::Const(_) | Self::Var(_) => Box::new(std::iter::empty()),
            Self::Unary(u) => Box::new(once(u.operand_mut())),
            Self::Binary(b) => Box::new([&mut *b.lhs, &mut *b.rhs].into_iter()),
            Self::Piecewise(p) => Box::new(
                p.r#if
                    .iter_mut()
                    .flat_map(|(body, condition)| [body, condition])
                    .chain(once(&mut *p.r#else)),
            ),
            Self::Embed(e) => Box::new(e.entries.iter_mut()),
        }
    }

    /// Returns the subexpression at the path, or `None` if the path does
    /// not exist. Each step of the path is the index of a direct
    /// subexpression, as [Node::children] gives them: 0 is the operand
    /// of a unary operation or the left operand of a binary operation, and
    /// 1 is the right operand. An empty path gives the node.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x + 2y".parse().unwrap();
    /// assert_eq!(n.get([1, 1]), Some(&Node::var("y")));
    /// assert_eq!(n.get([2]), None);
    /// ```
    pub fn get(&self, path: impl IntoIterator<Item = usize>) -> Option<&Node> {
        path.into_iter().try_fold(self, |n, index| n.child(index))
    }

    /// Returns the subexpression at the path, or `None` if the path does
    /// not exist. See [Node::get] for the meaning of the path.
    pub fn get_mut(&mut self, path: impl IntoIterator<Item = usize>) -> Option<&mut Node> {
        path.into_iter()
            .try_fold(self, |n, index| n.child_mut(index))
    }

    /// Returns the number of direct subexpressions of the node.
    fn child_count(&self) -> usize {
        match self {
            Self::Const(_) | Self::Var(_) => 0,
            Self::Unary(_) => 1,
            Self::Binary(_) => 2,
            Self::Piecewise(p) => 2 * p.r#if.len() + 1,
            Self::Embed(e) => e.entries.len(),
        }
    }

    /// Returns the indices of the direct subexpressions of the node, in
    /// increasing order. The range does not borrow the node.
    fn child_indices(&self) -> std::ops::Range<usize> {
        0..self.child_count()
    }

    /// Returns the direct subexpression with the index, or `None` if the
    /// node has no such subexpression. The index is the position of the
    /// subexpression in [Node::children]. The function does not allocate.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let n: Node = "x + 2".parse().unwrap();
    /// assert_eq!(n.child(0), Some(&Node::var("x")));
    /// assert_eq!(n.child(1), Some(&Node::constant(2)));
    /// assert_eq!(n.child(2), None);
    /// ```
    pub fn child(&self, index: usize) -> Option<&Node> {
        match self {
            Self::Const(_) | Self::Var(_) => None,
            Self::Unary(u) => (index == 0).then(|| u.operand()),
            Self::Binary(b) => match index {
                0 => Some(b.lhs()),
                1 => Some(b.rhs()),
                _ => None,
            },
            // The subexpressions are the body and the condition of each
            // branch, then the otherwise value.
            Self::Piecewise(p) => match p.r#if.get(index / 2) {
                Some((body, _)) if index.is_multiple_of(2) => Some(body),
                Some((_, condition)) => Some(condition),
                None => (index == 2 * p.r#if.len()).then(|| p.else_branch()),
            },
            Self::Embed(e) => e.entries.get(index),
        }
    }

    /// Returns the direct subexpression with the index, or `None` if the
    /// node has no such subexpression. See [Node::child]. The
    /// subexpression can change.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// let mut n: Node = "x + 2".parse().unwrap();
    /// *n.child_mut(1).unwrap() = Node::var("y");
    /// assert_eq!(n, "x + y".parse().unwrap());
    /// ```
    pub fn child_mut(&mut self, index: usize) -> Option<&mut Node> {
        match self {
            Self::Const(_) | Self::Var(_) => None,
            Self::Unary(u) => (index == 0).then(|| u.operand_mut()),
            Self::Binary(b) => match index {
                0 => Some(&mut *b.lhs),
                1 => Some(&mut *b.rhs),
                _ => None,
            },
            Self::Piecewise(p) => {
                let branches = p.r#if.len();
                match p.r#if.get_mut(index / 2) {
                    Some((body, _)) if index.is_multiple_of(2) => Some(body),
                    Some((_, condition)) => Some(condition),
                    None => (index == 2 * branches).then_some(&mut *p.r#else),
                }
            }
            Self::Embed(e) => e.entries.get_mut(index),
        }
    }
}

impl From<TyValue> for Node {
    fn from(v: TyValue) -> Self {
        Self::constant(v)
    }
}

/// Implements an arithmetic operator for `Node` with a [Binary] node, for each
/// pair of operand types. One operand is a `Node`, and the other operand is
/// a `Node` or a value.
macro_rules! node_operator {
    ($trait:ident, $method:ident, $($t:ty),*) => {
        impl std::ops::$trait<Node> for Node {
            type Output = Node;
            fn $method(self, rhs: Node) -> Node {
                Binary::$method(self, rhs).into()
            }
        }
        $(
            impl std::ops::$trait<$t> for Node {
                type Output = Node;
                fn $method(self, rhs: $t) -> Node {
                    Binary::$method(self, rhs).into()
                }
            }
            impl std::ops::$trait<Node> for $t {
                type Output = Node;
                fn $method(self, rhs: Node) -> Node {
                    Binary::$method(self, rhs).into()
                }
            }
        )*
    };
}

/// Implements `From` for `Node` for each type that converts to [TyValue]
/// without loss.
macro_rules! node_from_value {
    ($($t:ty),*) => {$(
        impl From<$t> for Node {
            fn from(v: $t) -> Self {
                Self::constant(v)
            }
        }
    )*};
}
node_from_value!(i32, i64, isize, u32, u64, usize, num::BigRational);

// The operators with a value operand accept only `i32` and `BigRational`.
// With more integer types, the compiler cannot infer the type of an integer
// literal such as the `2` in `(2 * x).to_string()`.
node_operator!(Add, add, i32, num::BigRational);
node_operator!(Sub, sub, i32, num::BigRational);
node_operator!(Mul, mul, i32, num::BigRational);
node_operator!(Div, div, i32, num::BigRational);

impl From<bool> for Node {
    fn from(v: bool) -> Self {
        Self::constant(v)
    }
}

/// Returns the negation of the expression.
impl std::ops::Neg for Node {
    type Output = Node;
    fn neg(self) -> Node {
        Unary::negate(self).into()
    }
}

impl From<Const> for Node {
    fn from(n: Const) -> Self {
        Self::Const(n)
    }
}
impl From<Binary> for Node {
    fn from(n: Binary) -> Self {
        Self::Binary(n)
    }
}
impl From<Unary> for Node {
    fn from(n: Unary) -> Self {
        Self::Unary(n)
    }
}
impl From<Var> for Node {
    fn from(n: Var) -> Self {
        Self::Var(n)
    }
}
impl From<Piecewise> for Node {
    fn from(p: Piecewise) -> Self {
        Self::Piecewise(p)
    }
}
impl From<Embed> for Node {
    fn from(e: Embed) -> Self {
        Self::Embed(e)
    }
}

impl fmt::Display for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.pretty_str(None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_basic() {
        let (x, y) = (Node::var("x"), Node::var("y"));
        assert_eq!(Node::try_from("3 + 5"), Ok(3 + Node::from(5)));
        assert_eq!(Node::try_from("-5"), Ok(-Node::from(5)));
        assert_eq!(Node::try_from("3--5"), Ok(3 - -Node::from(5)));
        assert_eq!(Node::try_from("3==5"), Ok(Binary::equals(3, 5).into()));
        assert_eq!(Node::try_from("3 > 5"), Ok(Binary::gt(3, 5).into()));
        assert_eq!(Node::try_from("5x"), Ok(5 * x.clone()));
        assert_eq!(
            Node::try_from("x ± 4 * y"),
            Ok(Binary::plus_or_minus(x, 4 * y).into())
        );
        assert_eq!(Node::try_from("sqrt(4)"), Ok(Binary::root(4, 2).into()));
        assert_eq!(Node::try_from("root(8, 3)"), Ok(Binary::root(8, 3).into()));
    }

    #[test]
    fn parse_piecewise() {
        let x = Node::var("x");
        assert_eq!(
            Node::try_from("{2x if x == 0; otherwise x}"),
            Ok(Node::from(Piecewise::new(
                vec![(2 * x.clone(), Binary::equals(x.clone(), 0).into())],
                x,
            )))
        );
    }

    #[test]
    fn fmt_basic() {
        let (a, b, x) = (Node::var("a"), Node::var("b"), Node::var("x"));
        assert_eq!((3 * (a.clone() + b.clone())).to_string(), "3 * (a + b)");
        assert_eq!(((a.clone() + b.clone()) * 3).to_string(), "(a + b) * 3");
        assert_eq!((3 + a.clone() * b.clone()).to_string(), "3 + a * b");
        assert_eq!((a * b + 3).to_string(), "a * b + 3");
        assert_eq!((3 - x.clone()).to_string(), "3 - x");
        assert_eq!(
            Node::from(Binary::plus_or_minus(3, x.clone())).to_string(),
            "3 ± x"
        );
        assert_eq!((3 - -Node::from(5)).to_string(), "3 - (-5)");
        assert_eq!((3 - Node::from(Unary::abs(5))).to_string(), "3 - |5|");
        assert_eq!(
            Node::from(Piecewise::new(
                vec![(2 * x.clone(), Binary::equals(x.clone(), 0).into())],
                x,
            ))
            .to_string(),
            "{2x if x == 0; otherwise x}"
        );
    }

    #[test]
    fn finite_eval_simple() {
        assert_eq!(
            Node::try_from("3.5 + 4.5").unwrap().finite_eval(&()),
            Ok(8.into()),
        );
        assert_eq!(
            Node::try_from("3 - 5").unwrap().finite_eval(&()),
            Ok((-2).into()),
        );
        assert_eq!(
            Node::try_from("9 - 3 * 2").unwrap().finite_eval(&()),
            Ok(3.into()),
        );
        assert_eq!(
            Node::try_from("root(8, 3) + sqrt(4)")
                .unwrap()
                .finite_eval(&()),
            Ok(4.into()),
        );
        assert_eq!(
            Node::try_from("min(2 + 1, max(4, 2))")
                .unwrap()
                .finite_eval(&()),
            Ok(3.into()),
        );

        assert_eq!(
            Node::try_from("x").unwrap().finite_eval(&()),
            Err(EvalError::UnknownIdent("x".to_string()))
        );
        assert_eq!(
            Node::try_from("x")
                .unwrap()
                .finite_eval(&vec![("x", 69.into())]),
            Ok(69.into()),
        );
    }

    #[test]
    fn finite_eval_piecewise() {
        assert_eq!(
            Node::try_from("{x if x > y; otherwise y}")
                .unwrap()
                .finite_eval(&vec![("x", 42.into()), ("y", 4.into())]),
            Ok(42.into()),
        );
        assert_eq!(
            Node::try_from("{x if x > y; otherwise y}")
                .unwrap()
                .finite_eval(&vec![("x", 1.into()), ("y", 4.into())]),
            Ok(4.into()),
        );
    }

    /// Evaluates the expression with no variables.
    fn eval_const(s: &str) -> Result<TyValue, EvalError> {
        Node::try_from(s).unwrap().finite_eval(&())
    }

    #[test]
    fn parse_rejects_trailing_input() {
        assert_eq!(
            Node::try_from("1.5x"),
            Err(ParseError::TrailingInput("x".to_string()))
        );
        assert_eq!(
            Node::try_from("2 3"),
            Err(ParseError::TrailingInput("3".to_string()))
        );
        assert_eq!(
            Node::try_from("x y"),
            Err(ParseError::TrailingInput("y".to_string()))
        );
        assert_eq!(Node::try_from(" x + 1 "), Node::try_from("x + 1"));
    }

    #[test]
    fn decimals_are_exact() {
        assert_eq!(
            Node::try_from("0.1"),
            Ok(Node::constant(num::BigRational::new(1.into(), 10.into())))
        );
        assert_eq!(
            Node::try_from("2.50"),
            Node::try_from("5 / 2").map(|n| { Node::constant(n.finite_eval(&()).unwrap()) })
        );
        let long = format!("{}.5", "9".repeat(400));
        assert!(Node::try_from(long.as_str()).is_ok());
    }

    #[test]
    fn integers_have_any_size() {
        let big: num::BigInt = num::BigInt::from(2).pow(100u32);
        let expected = |i: num::BigInt| Node::constant(num::BigRational::from_integer(i));
        assert_eq!(
            Node::try_from(big.to_string().as_str()),
            Ok(expected(big.clone()))
        );
        assert_eq!(
            Node::try_from(format!("{big}x").as_str()),
            Ok(Binary::mul(expected(big), Node::var("x")).into())
        );
    }

    #[test]
    fn printed_small_constant_parses_to_same_value() {
        let value = TyValue::Rational(num::BigRational::new(
            (-3).into(),
            num::BigInt::from(2).pow(104u32),
        ));
        let printed = Node::constant(value.clone()).to_string();
        assert_eq!(eval_const(&printed), Ok(value));
    }

    #[test]
    fn parse_errors_have_kinds() {
        assert!(matches!(Node::try_from("+"), Err(ParseError::Syntax(_))));
        assert_eq!("x".parse::<Node>(), Ok(Node::var("x")));
    }

    #[test]
    fn root_of_perfect_power_is_exact() {
        assert_eq!(eval_const("root(8, 3)"), Ok(2.into()));
        assert_eq!(eval_const("root(27, 3)"), Ok(3.into()));
        assert_eq!(eval_const("sqrt(4 / 9)"), Ok(eval_const("2 / 3").unwrap()));
        assert_eq!(eval_const("root(1, 7)"), Ok(1.into()));
        assert_eq!(eval_const("root(0, 2)"), Ok(0.into()));
    }

    #[test]
    fn root_of_other_value_is_approximate() {
        use num::ToPrimitive;
        let TyValue::Rational(r) = eval_const("sqrt(2)").unwrap() else {
            panic!("sqrt(2) is not a rational value");
        };
        assert!((r.to_f64().unwrap() - std::f64::consts::SQRT_2).abs() < 1e-12);
    }

    #[test]
    fn odd_root_of_negative_value_is_negative() {
        assert_eq!(eval_const("root(-8, 3)"), Ok(eval_const("-2").unwrap()));
        assert_eq!(eval_const("root(-1, 5)"), Ok(eval_const("-1").unwrap()));
    }

    #[test]
    fn even_root_of_negative_value_is_not_real() {
        assert_eq!(eval_const("sqrt(-4)"), Err(EvalError::NoRealValue));
        assert_eq!(eval_const("root(-1, 4)"), Err(EvalError::NoRealValue));
    }

    #[test]
    fn root_with_negative_index_is_reciprocal() {
        assert_eq!(eval_const("root(8, -3)"), Ok(eval_const("1 / 2").unwrap()));
        assert_eq!(eval_const("root(0, -3)"), Err(EvalError::DivByZero));
    }

    #[test]
    fn root_with_index_zero_fails() {
        assert_eq!(eval_const("root(8, 0)"), Err(EvalError::DivByZero));
    }

    #[test]
    fn negative_power_of_zero_fails() {
        assert_eq!(eval_const("pow(0, -1)"), Err(EvalError::DivByZero));
        assert_eq!(eval_const("pow(0, 0)"), Ok(1.into()));
        assert_eq!(eval_const("pow(2, -1)"), Ok(eval_const("1 / 2").unwrap()));
    }

    #[test]
    fn eval_simple() {
        assert_eq!(
            Node::try_from("3.5 + 4.5")
                .unwrap()
                .eval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![8.into()]),
        );
        assert_eq!(
            Node::try_from("9 - 3 * 2")
                .unwrap()
                .eval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![3.into()]),
        );

        assert_eq!(
            Node::try_from("5 ± 1")
                .unwrap()
                .eval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![6.into(), 4.into()]),
        );
        assert_eq!(
            Node::try_from("2 * (5 ± 1)")
                .unwrap()
                .eval(&())
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![12.into(), 8.into()]),
        );

        assert_eq!(
            Node::try_from("-{0±x if x > y; otherwise y}")
                .unwrap()
                .eval(&vec![("x", 2.into()), ("y", 1.into())])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![(-2).into(), 2.into()]),
        );
    }

    #[test]
    fn interval_eval() {
        assert_eq!(
            Node::try_from("x - 2y")
                .unwrap()
                .eval_interval(&vec![
                    ("x", (1.into(), 2.into())),
                    ("y", (5.into(), 6.into()))
                ])
                .unwrap()
                .collect::<Result<Vec<_>, _>>(),
            Ok(vec![((-11).into(), (-8).into())]),
        );

        // Smoke test over a large range
        for x in -8..=8 {
            for y in -8..=8 {
                assert!(
                    Node::try_from("sqrt(pow(-2 - x, 2) + pow(3 - y, 2)) + abs(x+y)")
                        .unwrap()
                        .eval_interval(&vec![
                            ("x", (x.into(), (x + 2).into())),
                            ("y", (y.into(), (y + 2).into())),
                        ])
                        .unwrap()
                        .collect::<Result<Vec<_>, _>>()
                        .is_ok(),
                );
            }
        }
    }

    #[test]
    fn get() {
        assert_eq!(
            Node::try_from("3 + 2*5").unwrap().get(vec![0].into_iter()),
            Some(&Node::constant(3)),
        );
        assert_eq!(
            Node::try_from("3 + 2*5")
                .unwrap()
                .get(vec![1, 0].into_iter()),
            Some(&Node::constant(2)),
        );
        assert_eq!(
            Node::try_from("3 + 2*5").unwrap().get(vec![1].into_iter()),
            Some(&Node::try_from("2 * 5").unwrap()),
        );
        assert_eq!(
            Node::try_from("3 + 2*5").unwrap().get(vec![].into_iter()),
            Some(&Node::try_from("3 + 2 * 5").unwrap()),
        );

        assert_eq!(
            Node::try_from("3 + 2*5").unwrap().get(vec![99].into_iter()),
            None,
        );

        // Piecewise
        let p: Node = Node::from(Piecewise::new(
            vec![(
                Node::try_from("x").unwrap(),
                Node::try_from("x == 0").unwrap(),
            )],
            Node::try_from("0").unwrap(),
        ));
        assert_eq!(p.get(vec![99].into_iter()), None);
        assert_eq!(
            p.get(vec![0].into_iter()),
            Some(&Node::try_from("x").unwrap()),
        );
        assert_eq!(
            p.get(vec![1].into_iter()),
            Some(&Node::try_from("x == 0").unwrap()),
        );
        assert_eq!(
            p.get(vec![2].into_iter()),
            Some(&Node::try_from("0").unwrap()),
        );
    }

    #[test]
    fn child_gives_each_subexpression_of_children() {
        for text in [
            "3",
            "x",
            "-x",
            "x + 2 * y",
            "{1 if x < 0; 2 if x < 5; otherwise y}",
        ] {
            let mut n = Node::try_from(text).unwrap();
            let children: Vec<Node> = n.children().cloned().collect();
            let by_index: Vec<Node> = (0..children.len())
                .map(|index| n.child(index).unwrap().clone())
                .collect();
            assert_eq!(by_index, children, "{text}");
            assert_eq!(n.child(children.len()), None, "{text}");

            let by_index_mut: Vec<Node> = (0..children.len())
                .map(|index| n.child_mut(index).unwrap().clone())
                .collect();
            assert_eq!(by_index_mut, children, "{text}");
            assert_eq!(n.child_mut(children.len()), None, "{text}");
        }
    }
}

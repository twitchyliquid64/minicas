//! The structure of an expression for the numeric evaluation, and the
//! derivative of the root with respect to each node.
use crate::eval::power;
use crate::float::Float;
use minicas_core::ast::{BinaryOp, EvalError, Node, NodeId, NodeIndex, UnaryOp};
use minicas_core::{EnumTy, NonFiniteFloat, TyValue};
use std::fmt;

/// The kind of an evaluation error, without the data of the error.
///
/// ```
/// # use minicas_core::ast::EvalError;
/// # use minicas_stats::ErrorKind;
/// assert_eq!(ErrorKind::from(&EvalError::DivByZero), ErrorKind::DivByZero);
/// assert_eq!(
///     ErrorKind::from(&EvalError::UnknownIdent("x".to_string())),
///     ErrorKind::UnknownIdent
/// );
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ErrorKind {
    /// See [EvalError::DivByZero].
    DivByZero,
    /// See [EvalError::NonInteger].
    NonInteger,
    /// See [EvalError::UnexpectedType].
    UnexpectedType,
    /// See [EvalError::UnknownIdent].
    UnknownIdent,
    /// See [EvalError::Multiple].
    Multiple,
    /// See [EvalError::UnboundedInterval].
    UnboundedInterval,
    /// See [EvalError::IndeterminatePredicate].
    IndeterminatePredicate,
    /// See [EvalError::NoRealValue].
    NoRealValue,
    /// See [EvalError::Overflow]. Also the kind for a value that is too
    /// large for a float.
    Overflow,
    /// See [EvalError::UnsupportedInterval].
    UnsupportedInterval,
}

impl From<&EvalError> for ErrorKind {
    fn from(e: &EvalError) -> Self {
        match e {
            EvalError::DivByZero => Self::DivByZero,
            EvalError::NonInteger => Self::NonInteger,
            EvalError::UnexpectedType(_) => Self::UnexpectedType,
            EvalError::UnknownIdent(_) => Self::UnknownIdent,
            EvalError::Multiple => Self::Multiple,
            EvalError::UnboundedInterval => Self::UnboundedInterval,
            EvalError::IndeterminatePredicate => Self::IndeterminatePredicate,
            EvalError::NoRealValue => Self::NoRealValue,
            EvalError::Overflow => Self::Overflow,
            EvalError::UnsupportedInterval => Self::UnsupportedInterval,
        }
    }
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::DivByZero => "division by zero",
            Self::NonInteger => "value that is not an integer",
            Self::UnexpectedType => "operand of an unexpected type",
            Self::UnknownIdent => "unknown variable",
            Self::Multiple => "more than one value",
            Self::UnboundedInterval => "unbounded interval",
            Self::IndeterminatePredicate => "indeterminate condition",
            Self::NoRealValue => "no real value",
            Self::Overflow => "overflow",
            Self::UnsupportedInterval => "unsupported interval evaluation",
        })
    }
}

/// The operator of a node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Op {
    /// A rational constant. The field is the position of the constant in
    /// [Program::constant_ids].
    Const(usize),
    /// A boolean constant.
    Bool(bool),
    /// A constant that is a variant of an enumeration. The field is the
    /// position of the variant in its type.
    Variant(usize),
    /// A variable. The field is the position of the variable in
    /// [Program::variables].
    Var(usize),
    Unary(UnaryOp),
    Binary(BinaryOp),
    Piecewise,
    /// An embedding. Its operands are its entries. The field is the
    /// position of its selector in [Program::selectors].
    Embed(usize),
}

/// An error from [Program::constants] or [Program::with_constants].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, thiserror::Error)]
pub enum ProgramError {
    /// The expression does not have the structure of the program.
    #[error("the expression does not have the structure of the program")]
    StructureMismatch,
    /// The number of values is not the number of constants of the program.
    #[error("the program has {expected} constants, but there are {found} values")]
    ConstantCount {
        /// The number of constants of the program.
        expected: usize,
        /// The number of values.
        found: usize,
    },
    /// A value for a constant is NaN or infinite.
    #[error("the value for the constant at position {position} is not finite")]
    NonFiniteConstant {
        /// The position of the constant in [Program::constant_ids].
        position: usize,
        /// The error of the conversion.
        #[source]
        source: NonFiniteFloat,
    },
}

/// The structure of an expression, in the form that the numeric evaluation
/// uses: the index of the nodes, the operator of each node, the variables,
/// the selectors of the embeddings and the positions of the rational
/// constants.
///
/// A program does not hold the values of the rational constants. Each
/// evaluation gets the values as a slice, with one value for each
/// identifier in [Program::constant_ids]. So one program evaluates each
/// expression that has the same structure, and a loop that changes only the
/// constants builds the program one time.
///
/// Two programs are equal if their expressions have the same structure.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, Program};
/// let n: Node = "3 * x + 1".parse().unwrap();
/// let program = Program::new(&n);
/// assert_eq!(program.variables().collect::<Vec<_>>(), vec!["x"]);
/// assert_eq!(program.constants::<f64>(&n), Ok(vec![3.0, 1.0]));
/// // The same program describes an expression with other constants.
/// assert!(program.describes(&"5 * x + 2".parse().unwrap()));
/// assert!(!program.describes(&"5 * x - 2".parse().unwrap()));
///
/// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
/// let mut evaluator = program.evaluator::<f64>(&batch);
/// let roots: Vec<_> = [[3.0, 1.0], [5.0, 2.0]]
///     .iter()
///     .map(|constants| evaluator.forward(1, constants).unwrap().root().real())
///     .collect();
/// assert_eq!(roots, vec![Some(7.0), Some(12.0)]);
/// ```
#[derive(Debug, Clone)]
pub struct Program {
    index: NodeIndex,
    /// The operator of each node, in pre-order.
    ops: Vec<Op>,
    /// The name of each variable, in the order of the first use. The
    /// selector of an embedding is a variable.
    variables: Vec<String>,
    /// Each different selector of an embedding: the position of its
    /// variable in `variables`, and its enumeration type.
    selectors: Vec<(usize, EnumTy)>,
    /// The identifier of each rational constant, in pre-order.
    constants: Vec<NodeId>,
}

impl PartialEq for Program {
    /// Compares the structure. The operators give the structure, except
    /// for the number of branches of a piecewise function, so the number
    /// of operands of each node is also compared.
    fn eq(&self, other: &Self) -> bool {
        let arities = |program: &Self| {
            program
                .index
                .ids()
                .map(|id| program.index.children(id).len())
                .collect::<Vec<_>>()
        };
        self.ops == other.ops
            && self.variables == other.variables
            && self.selectors == other.selectors
            && arities(self) == arities(other)
    }
}

impl Eq for Program {}

impl Program {
    /// Returns the program of the expression.
    pub fn new(expr: &Node) -> Self {
        let index = NodeIndex::new(expr);
        let variables =
            expr.variables()
                .map(|v| v.ident())
                .fold(Vec::<String>::new(), |mut names, name| {
                    if !names.iter().any(|known| known == name) {
                        names.push(name.to_string());
                    }
                    names
                });
        let position_of = |name: &str| {
            variables
                .iter()
                .position(|known| known == name)
                .expect("the list has each variable of the expression")
        };
        let selector_of =
            |e: &minicas_core::ast::Embed| (position_of(e.selector().ident()), e.ty().clone());
        let selectors = expr
            .iter()
            .filter_map(Node::as_embed)
            .map(selector_of)
            .fold(Vec::new(), |mut selectors, selector| {
                if !selectors.contains(&selector) {
                    selectors.push(selector);
                }
                selectors
            });
        let ops: Vec<Op> = expr
            .iter()
            .scan(0, |next_constant, n| {
                Some(match n {
                    Node::Const(c) => match c.value() {
                        TyValue::Bool(b) => Op::Bool(*b),
                        TyValue::Variant(v) => Op::Variant(v.index()),
                        TyValue::Rational(_) => {
                            let position = *next_constant;
                            *next_constant += 1;
                            Op::Const(position)
                        }
                    },
                    Node::Var(v) => Op::Var(position_of(v.ident())),
                    Node::Unary(u) => Op::Unary(u.op()),
                    Node::Binary(b) => Op::Binary(b.op()),
                    Node::Piecewise(_) => Op::Piecewise,
                    Node::Embed(e) => Op::Embed(
                        selectors
                            .iter()
                            .position(|selector| *selector == selector_of(e))
                            .expect("the list has the selector of each embedding"),
                    ),
                })
            })
            .collect();
        let constants = index
            .ids()
            .zip(&ops)
            .filter(|(_, op)| matches!(op, Op::Const(_)))
            .map(|(id, _)| id)
            .collect();
        Self {
            index,
            ops,
            variables,
            selectors,
            constants,
        }
    }

    /// Returns the index of the nodes.
    pub fn index(&self) -> &NodeIndex {
        &self.index
    }

    /// Returns an iterator over the names of the variables, in the order
    /// of their first use in the expression. Each name occurs one time.
    /// The selector of an embedding is a variable.
    pub fn variables(&self) -> impl Iterator<Item = &str> {
        self.variables.iter().map(String::as_str)
    }

    /// Returns each different selector of an embedding: the name of its
    /// variable and its enumeration type. [Op::Embed] holds a position in
    /// this list.
    pub(crate) fn selectors(&self) -> impl Iterator<Item = (&str, &EnumTy)> {
        self.selectors
            .iter()
            .map(|(variable, ty)| (self.variables[*variable].as_str(), ty))
    }

    /// Returns the identifier of each rational constant, in pre-order. An
    /// evaluation needs one value for each identifier, in this order.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::Program;
    /// let n: Node = "{2 * x if x < 4; otherwise 1}".parse().unwrap();
    /// let program = Program::new(&n);
    /// let paths: Vec<Vec<usize>> = program
    ///     .constant_ids()
    ///     .iter()
    ///     .map(|id| program.index().path(*id).unwrap().iter().collect())
    ///     .collect();
    /// assert_eq!(paths, vec![vec![0, 0], vec![1, 1], vec![2]]);
    /// ```
    pub fn constant_ids(&self) -> &[NodeId] {
        &self.constants
    }

    /// Returns true if the expression has the structure of the program:
    /// the same operators, variables, boolean constants and embeddings
    /// with the same enumeration types at the same positions. The values
    /// of the rational constants can be different.
    pub fn describes(&self, expr: &Node) -> bool {
        Self::new(expr) == *self
    }

    /// Returns the value of each rational constant of the expression, in
    /// the order of [Program::constant_ids]. A constant that is too large
    /// for the float type gives a value that is not finite. An evaluation
    /// with such a value has an overflow error at the constant.
    ///
    /// # Errors
    ///
    /// Returns [ProgramError::StructureMismatch] if the expression does
    /// not have the structure of the program.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Program, ProgramError};
    /// let program = Program::new(&"x / 4 + 0.5".parse().unwrap());
    /// assert_eq!(
    ///     program.constants::<f32>(&"x / 8 + 2".parse().unwrap()),
    ///     Ok(vec![8.0, 2.0])
    /// );
    /// assert_eq!(
    ///     program.constants::<f32>(&"x / 8".parse().unwrap()),
    ///     Err(ProgramError::StructureMismatch)
    /// );
    /// ```
    pub fn constants<F: Float>(&self, expr: &Node) -> Result<Vec<F>, ProgramError> {
        if !self.describes(expr) {
            return Err(ProgramError::StructureMismatch);
        }
        Ok(expr
            .iter()
            .filter_map(Node::as_const)
            .filter(|c| matches!(c.value(), TyValue::Rational(_)))
            .map(|c| F::from_f64(c.value().to_f64().unwrap_or(f64::NAN)))
            .collect())
    }

    /// Returns the expression with each rational constant replaced by the
    /// exact value of the float. `constants` has one value for each
    /// identifier in [Program::constant_ids].
    ///
    /// # Errors
    ///
    /// Returns [ProgramError::StructureMismatch] if the expression does
    /// not have the structure of the program,
    /// [ProgramError::ConstantCount] if the number of values is wrong, and
    /// [ProgramError::NonFiniteConstant] if a value is NaN or infinite.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::Program;
    /// let n: Node = "3 * x + 1".parse().unwrap();
    /// let program = Program::new(&n);
    /// assert_eq!(
    ///     program.with_constants(&n, &[0.5, 2.0]),
    ///     Ok("0.5 * x + 2".parse().unwrap())
    /// );
    /// ```
    pub fn with_constants<F: Float>(
        &self,
        expr: &Node,
        constants: &[F],
    ) -> Result<Node, ProgramError> {
        if !self.describes(expr) {
            return Err(ProgramError::StructureMismatch);
        }
        if constants.len() != self.constants.len() {
            return Err(ProgramError::ConstantCount {
                expected: self.constants.len(),
                found: constants.len(),
            });
        }
        self.constants.iter().zip(constants).enumerate().try_fold(
            expr.clone(),
            |mut expr, (position, (id, value))| {
                let value = TyValue::try_from(value.to_f64())
                    .map_err(|source| ProgramError::NonFiniteConstant { position, source })?;
                let path = self
                    .index
                    .path(*id)
                    .expect("the index has each constant of the program");
                *expr
                    .get_mut(path.iter())
                    .expect("the expression has the structure of the program") =
                    Node::constant(value);
                Ok(expr)
            },
        )
    }

    /// Returns the operator of the node.
    pub(crate) fn op(&self, id: NodeId) -> Op {
        self.ops[id.index()]
    }

    /// Returns an iterator over the identifier and the operator of each
    /// node, in pre-order.
    pub(crate) fn ops(&self) -> impl Iterator<Item = (NodeId, Op)> {
        self.index.ids().zip(self.ops.iter().copied())
    }

    /// Returns the values of the operands of the node.
    pub(crate) fn operands<F: Float>(
        &self,
        id: NodeId,
        values: &[NodeValue<F>],
    ) -> impl ExactSizeIterator<Item = NodeValue<F>> + Clone {
        self.index
            .children(id)
            .iter()
            .map(|child| values[child.index()])
    }

    /// Returns the values of the two operands of a binary operation, or
    /// `None` if the node does not have two operands with real values.
    pub(crate) fn real_operands<F: Float>(
        &self,
        id: NodeId,
        values: &[NodeValue<F>],
    ) -> Option<(F, F)> {
        match self.index.children(id) {
            [a, b] => values[a.index()].real().zip(values[b.index()].real()),
            _ => None,
        }
    }

    /// Writes the derivative of the root with respect to each node in
    /// `ids` to `out`. The derivative is `None` for a node that has no
    /// real value, and for a node that changes the root only through a
    /// condition.
    ///
    /// `abs`, `min` and `max` use a subgradient where they have no
    /// derivative. A piecewise function has the derivative 1 for the
    /// selected branch, and an embedding for the selected entry.
    ///
    /// `ids` must hold each node that has a value, and each node must come
    /// after the node that it is an operand of. `out` must be `None` for
    /// each node in `ids`. The function does not read or write `out` for a
    /// node that is not in `ids`, so the cost does not depend on the
    /// number of nodes that the evaluation did not reach.
    pub(crate) fn backward_over<F: Float>(
        &self,
        ids: impl Iterator<Item = NodeId>,
        values: &[NodeValue<F>],
        out: &mut [Option<F>],
    ) {
        if let (Some(root), Some(NodeValue::Real(_))) = (out.first_mut(), values.first()) {
            *root = Some(F::ONE);
        }
        self.propagate(ids, values, out);
    }

    /// Gives each node in `ids` that has a derivative in `out` the
    /// derivative of each of its operands. See [Program::backward_over],
    /// which first gives the root the derivative 1.
    ///
    /// The caller gives the derivative of each node that has no parent in
    /// `ids`. The entry of an embedding reads its derivative from the
    /// embedding.
    pub(crate) fn propagate<F: Float>(
        &self,
        ids: impl Iterator<Item = NodeId>,
        values: &[NodeValue<F>],
        out: &mut [Option<F>],
    ) {
        // A node comes before its subexpressions, so the derivative of a
        // node is known before its operands need it. The loop writes to
        // `out` at each step.
        for id in ids {
            let NodeValue::Real(value) = values[id.index()] else {
                continue;
            };
            // The selected entry of an embedding has the derivative of the
            // embedding. The entry reads it from the embedding, so the
            // embedding does not search for its selected entry.
            if let Some(embedding) = self
                .index
                .parent(id)
                .filter(|parent| matches!(self.op(*parent), Op::Embed(_)))
            {
                out[id.index()] = out[embedding.index()];
            }
            let Some(sensitivity) = out[id.index()] else {
                continue;
            };
            // Gives the operand its derivative, if the operand has a real
            // value and the derivative is finite.
            let mut give = |child: NodeId, partial: Option<F>| {
                if matches!(values[child.index()], NodeValue::Real(_)) {
                    out[child.index()] = partial
                        .filter(|p| p.is_finite())
                        .map(|p| sensitivity * p)
                        .filter(|s| s.is_finite());
                }
            };
            match (self.op(id), self.index.children(id)) {
                (Op::Unary(op), [a]) => {
                    if let NodeValue::Real(x) = values[a.index()] {
                        give(*a, Some(unary_partial(op, x)));
                    }
                }
                (Op::Binary(op), [a, b]) => {
                    if let Some((x, y)) = self.real_operands(id, values) {
                        let (lhs, rhs) = binary_partials(op, x, y, value);
                        give(*a, lhs);
                        give(*b, rhs);
                    }
                }
                (Op::Piecewise, operands) => {
                    if let Some(selected) = selected_operand(self.operands(id, values))
                        .and_then(|position| operands.get(position))
                    {
                        give(*selected, Some(F::ONE));
                    }
                }
                _ => {}
            }
        }
    }

    /// Writes an estimate of the absolute rounding error of each node to
    /// `out`, for an evaluation with `f64` floats. Each arithmetic
    /// operation adds a relative error of one unit in the last place, and
    /// passes on the errors of its operands, scaled by its partial
    /// derivatives. The estimate is `None` for a node with no real value.
    pub(crate) fn rounding(&self, values: &[NodeValue<f64>], out: &mut [Option<f64>]) {
        out.fill(None);
        // Reverse pre-order visits the subexpressions of a node before the
        // node. The loop writes to `out` at each step.
        for id in self.index.ids().rev() {
            let NodeValue::Real(value) = values[id.index()] else {
                continue;
            };
            // Returns the error that the operand passes on to the node.
            // `partial` is the derivative of the node with respect to the
            // operand.
            let pass = |operand: NodeId, partial: Option<f64>| {
                partial
                    .filter(|p| p.is_finite())
                    .zip(out[operand.index()])
                    .map(|(p, error)| p.abs() * error)
                    .filter(|error| error.is_finite())
                    .unwrap_or(0.0)
            };
            let passed = match (self.op(id), self.index.children(id)) {
                (Op::Unary(op), [a]) => {
                    pass(*a, values[a.index()].real().map(|x| unary_partial(op, x)))
                }
                (Op::Binary(op), [a, b]) => self.real_operands(id, values).map_or(0.0, |(x, y)| {
                    let (lhs, rhs) = binary_partials(op, x, y, value);
                    pass(*a, lhs) + pass(*b, rhs)
                }),
                (Op::Piecewise, operands) => selected_operand(self.operands(id, values))
                    .and_then(|position| operands.get(position))
                    .map_or(0.0, |selected| pass(*selected, Some(1.0))),
                // The selected entry is the one entry with a value.
                (Op::Embed(_), entries) => entries
                    .iter()
                    .filter(|entry| matches!(values[entry.index()], NodeValue::Real(_)))
                    .map(|entry| pass(*entry, Some(1.0)))
                    .sum(),
                _ => 0.0,
            };
            let own = match self.op(id) {
                Op::Binary(
                    BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Pow
                    | BinaryOp::Root,
                ) => f64::EPSILON * value.abs(),
                _ => 0.0,
            };
            out[id.index()] = Some(own + passed);
        }
    }
}

/// The result of one node for one sample, as a float.
///
/// ```
/// # use minicas_stats::NodeValue;
/// assert_eq!(NodeValue::Real(2.5f32).real(), Some(2.5));
/// assert_eq!(NodeValue::<f32>::Bool(true).real(), None);
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum NodeValue<F> {
    /// The node has this rational value, rounded to a float.
    Real(F),
    /// The node has this boolean value.
    Bool(bool),
    /// The node has the variant at this position of its enumeration type.
    Variant(usize),
    /// The node has no value.
    Error {
        /// The kind of the error.
        kind: ErrorKind,
        /// True if no operand of the node has an error, so the error
        /// starts at this node.
        origin: bool,
    },
    /// The evaluation did not use the node. The node is in a part of a
    /// piecewise function or in an entry of an embedding that the
    /// evaluation did not select.
    NotReached,
}

impl<F: Float> NodeValue<F> {
    /// Returns the value if it is a real number.
    pub fn real(&self) -> Option<F> {
        match self {
            Self::Real(x) => Some(*x),
            _ => None,
        }
    }
}

/// Returns the index of the operand that a piecewise function selects, or
/// `None` if a condition has no boolean value. The operands are the body
/// and the condition of each branch, then the otherwise value.
pub(crate) fn selected_operand<F: Float>(
    operands: impl ExactSizeIterator<Item = NodeValue<F>> + Clone,
) -> Option<usize> {
    let otherwise = operands.len().saturating_sub(1);
    // The conditions are the operands at the odd positions.
    let conditions = || operands.clone().take(otherwise).skip(1).step_by(2);
    conditions()
        .position(|condition| matches!(condition, NodeValue::Bool(true)))
        .map(|branch| 2 * branch)
        .or_else(|| {
            conditions()
                .all(|condition| matches!(condition, NodeValue::Bool(false)))
                .then_some(otherwise)
        })
}

/// Returns the derivative of a unary operation with the operand `a`. `abs`
/// has the subgradient 0 at zero. The derivative of the sine is the cosine,
/// and the derivative of the cosine is the negation of the sine.
#[inline]
pub(crate) fn unary_partial<F: Float>(op: UnaryOp, a: F) -> F {
    match op {
        UnaryOp::Negate => -F::ONE,
        UnaryOp::Abs if a > F::ZERO => F::ONE,
        UnaryOp::Abs if a < F::ZERO => -F::ONE,
        UnaryOp::Abs => F::ZERO,
        UnaryOp::Sin => a.cos(),
        UnaryOp::Cos => -a.sin(),
    }
}

/// Returns the partial derivatives of a binary operation with the operands
/// `a` and `b` and the result `value`: the derivative with respect to `a`,
/// then the derivative with respect to `b`.
#[inline]
pub(crate) fn binary_partials<F: Float>(
    op: BinaryOp,
    a: F,
    b: F,
    value: F,
) -> (Option<F>, Option<F>) {
    (
        left_partial(op, a, b, value),
        right_partial(op, a, b, value),
    )
}

/// Returns the partial derivative of a binary operation with respect to
/// its left operand. `a` and `b` are the operands and `value` is the
/// result.
#[inline]
pub(crate) fn left_partial<F: Float>(op: BinaryOp, a: F, b: F, value: F) -> Option<F> {
    match op {
        BinaryOp::Add | BinaryOp::Sub => Some(F::ONE),
        BinaryOp::Mul => Some(b),
        BinaryOp::Div => Some(F::ONE / b),
        // d/da a^b = b * a^(b-1). A power with a value has an integer
        // exponent, so the integer power gives the factor. It is faster
        // than the power with a float exponent.
        BinaryOp::Pow => Some(b * power(a, b - F::ONE)),
        // The root is a^(1/b), and d/da = a^(1/b) / (b * a).
        BinaryOp::Root => Some(value / (b * a)),
        // The derivative of `min` and `max` is 1 for the selected operand.
        BinaryOp::Min => Some(if a <= b { F::ONE } else { F::ZERO }),
        BinaryOp::Max => Some(if a >= b { F::ONE } else { F::ZERO }),
        // The remainder is a - b * floor(a / b). The floored quotient is
        // constant between two multiples of `b`.
        BinaryOp::Rem => Some(F::ONE),
        // A comparison has a boolean value, so it has no derivative. `±`
        // has more than one value.
        BinaryOp::Cmp(_) | BinaryOp::PlusOrMinus => None,
    }
}

/// Returns the partial derivative of a binary operation with respect to
/// its right operand. `a` and `b` are the operands and `value` is the
/// result.
///
/// The derivative of a power or a root needs a logarithm. A caller that
/// does not need this derivative must not call the function.
#[inline]
pub(crate) fn right_partial<F: Float>(op: BinaryOp, a: F, b: F, value: F) -> Option<F> {
    match op {
        BinaryOp::Add => Some(F::ONE),
        BinaryOp::Sub => Some(-F::ONE),
        BinaryOp::Mul => Some(a),
        BinaryOp::Div => Some(-a / (b * b)),
        // d/db a^b = a^b * ln(a) for a > 0.
        BinaryOp::Pow => (a > F::ZERO).then(|| value * a.ln()),
        // The root is a^(1/b), and d/db = -a^(1/b) * ln(a) / b^2 for a > 0.
        BinaryOp::Root => (a > F::ZERO).then(|| -value * a.ln() / (b * b)),
        BinaryOp::Min => Some(if a <= b { F::ZERO } else { F::ONE }),
        BinaryOp::Max => Some(if a >= b { F::ZERO } else { F::ONE }),
        // The remainder is a - b * floor(a / b), so d/db = -floor(a / b).
        // The floored quotient is (a - value) / b.
        BinaryOp::Rem => Some((value - a) / b),
        BinaryOp::Cmp(_) | BinaryOp::PlusOrMinus => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Batch;

    /// The results of each node for one sample.
    struct SamplePass {
        values: Vec<NodeValue<f64>>,
        sensitivities: Vec<Option<f64>>,
        rounding: Vec<Option<f64>>,
        residual: Option<f64>,
    }

    /// Evaluates the expression for the first sample of the batch.
    fn run_batch(n: &Node, batch: &Batch) -> (Program, SamplePass) {
        let program = Program::new(n);
        let constants: Vec<f64> = program.constants(n).unwrap();
        let pass = {
            let mut evaluator = program.evaluator::<f64>(batch);
            let backward = evaluator.forward(0, &constants).unwrap().backward();
            let values: Vec<_> = program
                .index()
                .ids()
                .map(|id| backward.value(id).unwrap())
                .collect();
            let mut rounding = vec![None; values.len()];
            program.rounding(&values, &mut rounding);
            SamplePass {
                sensitivities: program
                    .index()
                    .ids()
                    .map(|id| backward.sensitivity(id))
                    .collect(),
                residual: backward.residual(),
                values,
                rounding,
            }
        };
        (program, pass)
    }

    /// Evaluates the expression for one sample with the given variables.
    fn run(expr: &str, vars: &[(&str, f64)]) -> (Program, SamplePass) {
        let n: Node = expr.parse().unwrap();
        let batch = Batch::new(vars.iter().map(|(name, x)| (*name, vec![*x]))).unwrap();
        run_batch(&n, &batch)
    }

    /// Returns the derivative of the expression with respect to the
    /// variable, by a central finite difference.
    fn finite_difference(expr: &str, vars: &[(&str, f64)], var: &str) -> f64 {
        let h = 1e-6;
        let root = |shift: f64| {
            let shifted: Vec<(&str, f64)> = vars
                .iter()
                .map(|(name, x)| (*name, if *name == var { x + shift } else { *x }))
                .collect();
            run(expr, &shifted).1.values[0].real().unwrap()
        };
        (root(h) - root(-h)) / (2.0 * h)
    }

    /// Returns the sum of the sensitivities of each occurrence of the
    /// variable.
    fn sensitivity_of(expr: &str, vars: &[(&str, f64)], var: &str) -> f64 {
        let n: Node = expr.parse().unwrap();
        let (_, pass) = run(expr, vars);
        n.iter()
            .zip(&pass.sensitivities)
            .filter(|(sub, _)| sub.as_var().is_some_and(|v| v.ident() == var))
            .filter_map(|(_, s)| *s)
            .sum()
    }

    #[test]
    fn sensitivities_agree_with_finite_differences() {
        let vars = [("x", 1.5), ("y", -0.75), ("z", 2.25)];
        [
            "x + y * z",
            "x - y / z",
            "x * x * y",
            "(x + y) / (z - x)",
            "pow(x, 3) + pow(z, 2) * y",
            "sqrt(z) * x",
            "root(z + x, 3)",
            "|y| * x + |z|",
            "-(x * y) + z",
            "min(x, z) * max(y, x)",
            "{x * y if x > z; z * z if y < 0; otherwise x}",
            "pow(x + z, 2) / |y - z|",
        ]
        .into_iter()
        .for_each(|expr| {
            vars.iter().for_each(|(var, _)| {
                let expected = finite_difference(expr, &vars, var);
                let found = sensitivity_of(expr, &vars, var);
                assert!(
                    (expected - found).abs() < 1e-5 * (1.0 + expected.abs()),
                    "d({expr})/d{var}: expected {expected}, found {found}"
                );
            });
        });
    }

    #[test]
    fn root_has_sensitivity_one() {
        let (_, pass) = run("x * 2", &[("x", 3.0)]);
        assert_eq!(pass.sensitivities[0], Some(1.0));
    }

    #[test]
    fn nodes_under_a_condition_have_no_sensitivity() {
        let (program, pass) = run("{x if x + 1 > 0; otherwise 2}", &[("x", 3.0)]);
        let condition = program.index().id_at([1]).unwrap();
        let in_condition = program.index().id_at([1, 0, 0]).unwrap();
        assert_eq!(pass.sensitivities[condition.index()], None);
        assert_eq!(pass.sensitivities[in_condition.index()], None);
        // The selected body has the sensitivity of the piecewise function.
        let body = program.index().id_at([0]).unwrap();
        assert_eq!(pass.sensitivities[body.index()], Some(1.0));
        // The otherwise value is not reached.
        let otherwise = program.index().id_at([2]).unwrap();
        assert_eq!(pass.values[otherwise.index()], NodeValue::NotReached);
        assert_eq!(pass.sensitivities[otherwise.index()], None);
    }

    #[test]
    fn error_at_the_root_gives_no_sensitivities_and_no_residual() {
        let n: Node = "x / (x - 1)".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0])])
            .unwrap()
            .with_targets(vec![5.0])
            .unwrap();
        let (_, pass) = run_batch(&n, &batch);
        assert_eq!(
            pass.values[0],
            NodeValue::Error {
                kind: ErrorKind::DivByZero,
                origin: true
            }
        );
        assert!(pass.sensitivities.iter().all(Option::is_none));
        assert_eq!(pass.residual, None);
    }

    #[test]
    fn propagated_error_is_not_an_origin() {
        let (program, pass) = run("1 + x / 0", &[("x", 1.0)]);
        let division = program.index().id_at([1]).unwrap();
        assert_eq!(
            pass.values[0],
            NodeValue::Error {
                kind: ErrorKind::DivByZero,
                origin: false
            }
        );
        assert_eq!(
            pass.values[division.index()],
            NodeValue::Error {
                kind: ErrorKind::DivByZero,
                origin: true
            }
        );
    }

    #[test]
    fn residual_is_the_target_minus_the_root() {
        let n: Node = "2x".parse().unwrap();
        let batch = Batch::new([("x", vec![3.0])])
            .unwrap()
            .with_targets(vec![10.0])
            .unwrap();
        let (_, pass) = run_batch(&n, &batch);
        assert_eq!(pass.residual, Some(4.0));
    }

    #[test]
    fn rounding_estimate_is_large_for_a_cancellation() {
        let vars = [("x", 1.0 + 1e-6), ("y", 1.0)];
        let relative = |expr: &str| {
            let (_, pass) = run(expr, &vars);
            pass.rounding[0].unwrap() / pass.values[0].real().unwrap().abs()
        };
        let expanded = relative("x * x - y * y");
        let factored = relative("(x - y) * (x + y)");
        assert!(factored < 10.0 * f64::EPSILON);
        assert!(expanded > 1e4 * factored);
    }

    #[test]
    fn leaves_have_no_rounding_error() {
        let (_, pass) = run("x + 1", &[("x", 0.1)]);
        assert_eq!(pass.rounding[1], Some(0.0));
        assert_eq!(pass.rounding[2], Some(0.0));
        assert!(pass.rounding[0].unwrap() > 0.0);
    }

    #[test]
    fn selected_operand_follows_the_conditions() {
        let (t, f, x) = (
            NodeValue::Bool(true),
            NodeValue::Bool(false),
            NodeValue::Real(1.0f64),
        );
        assert_eq!(
            selected_operand([NodeValue::NotReached, f, x, t, NodeValue::NotReached].into_iter()),
            Some(2)
        );
        assert_eq!(
            selected_operand([NodeValue::NotReached, f, x].into_iter()),
            Some(2)
        );
        let error = NodeValue::<f64>::Error {
            kind: ErrorKind::DivByZero,
            origin: true,
        };
        assert_eq!(
            selected_operand([NodeValue::NotReached, error, NodeValue::NotReached].into_iter()),
            None
        );
    }
}

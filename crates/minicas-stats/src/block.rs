//! The evaluation of a program for blocks of samples.
//!
//! [Evaluator](crate::Evaluator) evaluates one sample at a time, so it
//! reads the operator of each node again for each sample. A
//! [BlockEvaluator] evaluates each node for a block of samples: it reads
//! the operator one time, and a loop with no branches computes the values
//! of the block. The compiler can change such a loop to vector
//! instructions.
//!
//! The two evaluators give the same results. They use the same functions
//! for the result and the partial derivatives of each operator.
//!
//! [BlockEvaluator::set_column] replaces the values of one variable, so a
//! loop that changes the values of a variable at each step builds the
//! evaluator one time.
use crate::batch::Batch;
use crate::eval::{arithmetic, binary, compare, finite, origin, passed, propagated, unary};
use crate::float::Float;
use crate::program::{
    ErrorKind, NodeValue, Op, Program, ProgramError, left_partial, right_partial, unary_partial,
};
use minicas_core::ast::{BinaryOp, CmpOp, NodeId, UnaryOp};
use std::mem::take;
use std::ops::Range;

/// The largest number of samples of a block. The buffers of an expression
/// with some tens of nodes stay in the cache of the processor at this
/// size. The benchmarks give nearly the same times for each size from 128
/// to 2048.
pub(crate) const BLOCK_SIZE: usize = 512;

/// The results that [BlockEvaluator::run] computes.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, Pass, Program};
/// let n: Node = "3 * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
/// let program = Program::new(&n);
/// let mut evaluator = program.block_evaluator::<f64>(&batch);
/// let mut derivatives = Vec::new();
/// // A forward pass computes no derivatives.
/// evaluator
///     .run(&[3.0], Pass::Forward, |block| block.derivatives(1, &mut derivatives))
///     .unwrap();
/// assert_eq!(derivatives, vec![]);
/// evaluator
///     .run(&[3.0], Pass::Backward, |block| block.derivatives(1, &mut derivatives))
///     .unwrap();
/// assert_eq!(derivatives, vec![(0, 2.0)]);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Pass {
    /// The value of each node.
    Forward,
    /// The value of each node, and the derivative of the root with respect
    /// to each constant.
    Backward,
}

/// An error from [BlockEvaluator::set_column].
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum ColumnError {
    /// The program has no variable with the name.
    #[error("the program has no variable `{0}`")]
    UnknownVariable(String),
    /// The batch of the evaluator has no column of real values for the
    /// variable: it has no column with the name, or the column holds
    /// variants of an enumeration type.
    #[error("the batch has no column of real values for the variable `{0}`")]
    NoRealColumn(String),
    /// The number of values is not the number of samples.
    #[error(
        "there are {found} values for the variable `{name}`, but the batch has {expected} samples"
    )]
    LengthMismatch {
        /// The name of the variable.
        name: String,
        /// The number of samples of the batch.
        expected: usize,
        /// The number of values.
        found: usize,
    },
}

/// The values of one variable of a program for each sample.
#[derive(Debug, Clone)]
enum Input<F> {
    /// A rational variable.
    Real {
        values: Vec<F>,
        /// True if each value is finite. A value of the batch can be too
        /// large for the float type.
        finite: bool,
    },
    /// A variable that has a variant of an enumeration type: the position
    /// of the variant in its type.
    Category(Vec<u32>),
    /// The batch does not have the variable.
    Missing,
}

/// One operand of an operation on a block: one value for all samples, or
/// one value for each sample.
#[derive(Debug, Clone, Copy)]
enum Operand<'a, T> {
    Uniform(T),
    Column(&'a [T]),
}

impl<'a, T: Copy> Operand<'a, T> {
    /// Returns one value for each of the `len` samples. `scratch` holds
    /// the values of a uniform operand.
    fn column<'b>(self, scratch: &'b mut Vec<T>, len: usize) -> &'b [T]
    where
        'a: 'b,
    {
        match self {
            Self::Uniform(value) => {
                scratch.clear();
                scratch.resize(len, value);
                scratch
            }
            Self::Column(values) => values,
        }
    }
}

/// Replaces the content of `out` with the result of `f` for each pair of
/// values of the two operands. `len` is the number of samples.
#[inline]
fn zip_into<A: Copy, B: Copy, T: Clone>(
    a: Operand<'_, A>,
    b: Operand<'_, B>,
    len: usize,
    out: &mut Vec<T>,
    f: impl Fn(A, B) -> T,
) {
    out.clear();
    // Each arm is one loop over slices, with no branch for the kind of
    // the operand.
    match (a, b) {
        (Operand::Column(a), Operand::Column(b)) => {
            out.extend(a.iter().zip(b).map(|(x, y)| f(*x, *y)));
        }
        (Operand::Column(a), Operand::Uniform(y)) => out.extend(a.iter().map(|x| f(*x, y))),
        (Operand::Uniform(x), Operand::Column(b)) => out.extend(b.iter().map(|y| f(x, *y))),
        (Operand::Uniform(x), Operand::Uniform(y)) => out.resize(len, f(x, y)),
    }
}

/// The results of one node for the samples of a block.
#[derive(Debug, Clone, Copy)]
enum View<'a, F> {
    /// Each sample has this result.
    Uniform(NodeValue<F>),
    /// Each sample has a real value.
    Reals(&'a [F]),
    /// Each sample has a boolean value.
    Bools(&'a [bool]),
    /// Each sample has the variant at this position of its type.
    Variants(&'a [u32]),
    /// The samples have results of different kinds.
    Mixed(&'a [NodeValue<F>]),
}

impl<'a, F: Float> View<'a, F> {
    /// Returns the result of the sample at `row` of the block.
    #[inline]
    fn get(&self, row: usize) -> NodeValue<F> {
        match self {
            Self::Uniform(value) => *value,
            Self::Reals(values) => NodeValue::Real(values[row]),
            Self::Bools(values) => NodeValue::Bool(values[row]),
            // The cast is exact: the position fits in a `u32`.
            Self::Variants(positions) => NodeValue::Variant(positions[row] as usize),
            Self::Mixed(values) => values[row],
        }
    }

    /// Returns the real values, or `None` if a sample can have a result
    /// that is not a real value.
    fn reals(&self) -> Option<Operand<'a, F>> {
        match *self {
            Self::Uniform(NodeValue::Real(x)) => Some(Operand::Uniform(x)),
            Self::Reals(values) => Some(Operand::Column(values)),
            _ => None,
        }
    }

    /// Returns the boolean values, or `None` if a sample can have a
    /// result that is not a boolean value.
    fn bools(&self) -> Option<Operand<'a, bool>> {
        match *self {
            Self::Uniform(NodeValue::Bool(b)) => Some(Operand::Uniform(b)),
            Self::Bools(values) => Some(Operand::Column(values)),
            _ => None,
        }
    }
}

/// The buffer of a [Buffer] that holds the results of the block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Reals,
    Bools,
    Mixed,
}

/// The results of one node for the samples of a block. The buffers keep
/// their memory from one block to the next block.
#[derive(Debug, Clone)]
struct Buffer<F> {
    kind: Kind,
    reals: Vec<F>,
    bools: Vec<bool>,
    mixed: Vec<NodeValue<F>>,
}

impl<F> Default for Buffer<F> {
    /// Returns a buffer with no results.
    fn default() -> Self {
        Self {
            kind: Kind::Mixed,
            reals: Vec::new(),
            bools: Vec::new(),
            mixed: Vec::new(),
        }
    }
}

impl<F: Float> Buffer<F> {
    /// Computes the result of each of the `len` samples with `f`. Returns
    /// the buffer that holds the results. This is the path for a block in
    /// which a sample has an error or a result of an unexpected type.
    fn fill_rows(&mut self, len: usize, f: impl Fn(usize) -> NodeValue<F>) -> Kind {
        self.mixed.clear();
        self.mixed.extend((0..len).map(f));
        self.settle()
    }

    /// Moves the results in `mixed` to `reals` if each result is a real
    /// value, or to `bools` if each result is a boolean value. Returns the
    /// buffer that holds the results. The operations on a node that has
    /// the results in `reals` or `bools` are faster.
    fn settle(&mut self) -> Kind {
        self.reals.clear();
        self.reals
            .extend(self.mixed.iter().map_while(NodeValue::real));
        if self.reals.len() == self.mixed.len() {
            return Kind::Reals;
        }
        self.bools.clear();
        self.bools.extend(self.mixed.iter().map_while(|v| match v {
            NodeValue::Bool(b) => Some(*b),
            _ => None,
        }));
        if self.bools.len() == self.mixed.len() {
            Kind::Bools
        } else {
            Kind::Mixed
        }
    }
}

/// A source of derivatives of the root with respect to constants. The
/// derivative with respect to a node that has the same value for each
/// sample gives the derivative with respect to each constant in it.
#[derive(Debug, Clone, Copy)]
enum Emitter {
    /// A node that has the same value for each sample. Its parent does
    /// not.
    Uniform(NodeId),
    /// An embedding. The source for a sample is the selected entry, if
    /// that entry has the same value for each sample. The field is the
    /// position of the selector in the selectors of the program.
    Embed(NodeId, usize),
}

/// The properties of the nodes of a program for one batch that do not
/// depend on the values of the constants.
#[derive(Debug, Clone)]
struct Plan {
    /// For each node, true if the node has the same result for each
    /// sample: its subexpressions have no variable of the batch.
    uniform: Vec<bool>,
    /// The nodes that are uniform, in pre-order.
    uniform_ids: Vec<NodeId>,
    /// The nodes that need a buffer for their results, in pre-order: the
    /// nodes that are not uniform and that are not a column of the batch.
    computed: Vec<NodeId>,
    /// For each node, true if the node is uniform or the evaluation of a
    /// block computes its results.
    evaluated: Vec<bool>,
    /// For each node, true if the backward pass computes the derivative
    /// of the root with respect to the node.
    wants: Vec<bool>,
    /// For each node, true if the backward pass writes the derivative of
    /// the root with respect to the node for each sample, because a
    /// caller requested the node or a node below it.
    columns: Vec<bool>,
    /// The uniform nodes that give derivatives to their constants. They
    /// have no uniform parent.
    seeds: Vec<NodeId>,
    /// For each node, the positions of the constants in its
    /// subexpressions in the constants of the program.
    constants: Vec<Range<usize>>,
    /// The sources of the derivatives, in pre-order.
    emitters: Vec<Emitter>,
}

impl Plan {
    /// Returns the plan of the program for the inputs and the selectors of
    /// a batch. The backward pass computes the derivative of the root with
    /// respect to each node in `requested`, if the node can have one. It
    /// also computes the derivatives that the constants need. `active`
    /// holds for each constant of the program true if a caller reads the
    /// derivative of the root with respect to the constant.
    fn new<F>(
        program: &Program,
        inputs: &[Input<F>],
        selectors: &[Result<Vec<u32>, ErrorKind>],
        requested: &[NodeId],
        active: &[bool],
    ) -> Self {
        let index = program.index();
        let ids: Vec<NodeId> = index.ids().collect();
        let count = ids.len();
        let is_embed = |id: NodeId| matches!(program.op(id), Op::Embed(_));

        // Reverse pre-order visits the operands of a node before the node.
        let mut uniform = vec![false; count];
        let mut constant_count = vec![0usize; count];
        // For each node, the number of active constants in its
        // subexpressions.
        let mut active_count = vec![0usize; count];
        for id in ids.iter().rev() {
            let children = index.children(*id);
            let all_uniform = children.iter().all(|child| uniform[child.index()]);
            uniform[id.index()] = match program.op(*id) {
                Op::Const(_) | Op::Bool(_) | Op::Variant(_) => true,
                Op::Var(position) => matches!(inputs[position], Input::Missing),
                Op::Unary(_) | Op::Binary(_) | Op::Piecewise => all_uniform,
                // An embedding with no column for its selector has the
                // same error for each sample.
                Op::Embed(selector) => selectors[selector].is_err(),
            };
            constant_count[id.index()] = usize::from(matches!(program.op(*id), Op::Const(_)))
                + children
                    .iter()
                    .map(|child| constant_count[child.index()])
                    .sum::<usize>();
            active_count[id.index()] =
                usize::from(matches!(program.op(*id), Op::Const(position) if active[position]))
                    + children
                        .iter()
                        .map(|child| active_count[child.index()])
                        .sum::<usize>();
        }
        // The constants of a subexpression are adjacent in pre-order.
        let constants: Vec<Range<usize>> = ids
            .iter()
            .scan(0, |before, id| {
                let start = *before;
                *before += usize::from(matches!(program.op(*id), Op::Const(_)));
                Some(start..start + constant_count[id.index()])
            })
            .collect();

        // Pre-order visits a node before its operands. A node is live if
        // no node above it is uniform, so the evaluation of a block needs
        // its results. A node is differentiable if the root can have a
        // derivative with respect to it.
        let mut live = vec![false; count];
        let mut differentiable = vec![false; count];
        live[0] = true;
        differentiable[0] = true;
        for id in &ids {
            let passes = |position: usize| match program.op(*id) {
                Op::Binary(BinaryOp::Cmp(_) | BinaryOp::PlusOrMinus) => false,
                // The conditions are the operands at the odd positions.
                Op::Piecewise => position.is_multiple_of(2),
                _ => true,
            };
            for (position, child) in index.children(*id).iter().enumerate() {
                live[child.index()] = live[id.index()] && !uniform[id.index()];
                differentiable[child.index()] = differentiable[id.index()] && passes(position);
            }
        }

        let direct = |id: NodeId| match program.op(id) {
            Op::Var(position) => !matches!(inputs[position], Input::Real { finite: false, .. }),
            _ => false,
        };
        let computed: Vec<NodeId> = ids
            .iter()
            .copied()
            .filter(|id| live[id.index()] && !uniform[id.index()] && !direct(*id))
            .collect();
        // A node with no active constant in its subexpressions needs no
        // derivative for the constants.
        let has_derivative = |id: NodeId| {
            live[id.index()] && differentiable[id.index()] && active_count[id.index()] > 0
        };
        let seeds: Vec<NodeId> = ids
            .iter()
            .copied()
            .filter(|id| uniform[id.index()] && has_derivative(*id))
            .collect();
        // An embedding does not write the derivative of a uniform entry
        // for each sample. A sample reads the derivative of its selected
        // entry from the embedding.
        let for_constants: Vec<bool> = ids
            .iter()
            .map(|id| {
                let in_embedding = index.parent(*id).is_some_and(is_embed);
                has_derivative(*id) && !direct(*id) && !(uniform[id.index()] && in_embedding)
            })
            .collect();
        // A requested node gets its derivative from its parent, so each
        // node above it also needs a derivative. A node with a uniform
        // parent gets no derivative for each sample: the backward pass
        // does not visit the operands of a uniform node.
        let in_uniform = |id: NodeId| index.parent(id).is_some_and(|p| uniform[p.index()]);
        // An identifier that the program does not have requests nothing.
        let mut on_request = vec![false; count];
        for id in requested.iter().filter(|id| id.index() < count) {
            std::iter::successors(Some(*id), |id| index.parent(*id))
                .filter(|id| live[id.index()] && differentiable[id.index()] && !in_uniform(*id))
                .for_each(|id| on_request[id.index()] = true);
        }
        let wants: Vec<bool> = for_constants
            .iter()
            .zip(&on_request)
            .map(|(a, b)| *a || *b)
            .collect();
        let evaluated = live.iter().zip(&uniform).map(|(a, b)| *a || *b).collect();
        let emitters = ids
            .iter()
            .filter(|id| for_constants[id.index()])
            .filter_map(|id| match program.op(*id) {
                _ if uniform[id.index()] => Some(Emitter::Uniform(*id)),
                Op::Embed(selector) => Some(Emitter::Embed(*id, selector)),
                _ => None,
            })
            .collect();
        let uniform_ids = ids
            .iter()
            .copied()
            .filter(|id| uniform[id.index()])
            .collect();
        Self {
            uniform,
            uniform_ids,
            computed,
            evaluated,
            wants,
            columns: on_request,
            seeds,
            constants,
            emitters,
        }
    }
}

/// Evaluates a [Program] for the samples of a batch with floats of the
/// type `F`, one block of samples at a time.
///
/// The results agree with [Evaluator](crate::Evaluator), with these
/// differences:
///
/// - The evaluator computes each node for each sample of a block, also a
///   node in a branch of a piecewise function or in an entry of an
///   embedding that a sample does not select. Such a result has no effect
///   on the result of the root, on a margin or on a derivative. The cost
///   of a block grows with the number of entries of an embedding that
///   have a variable. An entry with no variable has no cost for a block.
/// - The derivative with respect to a constant in a subexpression with no
///   variable is the product of the derivative with respect to that
///   subexpression and the derivative of that subexpression. The rounding
///   error of the product can differ in the last bit.
///
/// [BlockEvaluator::run] evaluates each sample with the constants that the
/// caller gives, and gives the results of each block of samples to a
/// function. A [Block] gives the results of each sample.
///
/// ```
/// use minicas_core::ast::Node;
/// use minicas_stats::{Batch, Pass, Program};
///
/// // The target is 3x. Fit the constant with gradient descent.
/// let n: Node = "1 * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])])
///     .unwrap()
///     .with_targets(vec![3.0, 6.0, 9.0])
///     .unwrap();
/// let program = Program::new(&n);
/// let mut evaluator = program.block_evaluator::<f64>(&batch);
/// let mut constants: Vec<f64> = program.constants(&n).unwrap();
/// // The buffer for the derivatives of one sample.
/// let mut derivatives = Vec::new();
/// for _ in 0..100 {
///     // The gradient of the loss with respect to each constant.
///     let mut gradient = vec![0.0; constants.len()];
///     evaluator
///         .run(&constants, Pass::Backward, |block| {
///             for row in 0..block.len() {
///                 let Some(residual) = block.residual(row) else {
///                     continue;
///                 };
///                 derivatives.clear();
///                 block.derivatives(row, &mut derivatives);
///                 for (position, derivative) in &derivatives {
///                     gradient[*position] -= residual * derivative;
///                 }
///             }
///         })
///         .unwrap();
///     constants
///         .iter_mut()
///         .zip(&gradient)
///         .for_each(|(constant, g)| *constant -= 0.05 * g);
/// }
/// assert!((constants[0] - 3.0).abs() < 1e-9);
/// ```
#[derive(Debug, Clone)]
pub struct BlockEvaluator<'a, F> {
    program: &'a Program,
    /// The nodes that [BlockEvaluator::with_sensitivities] got.
    requested: Vec<NodeId>,
    /// For each constant of the program, true if the backward pass
    /// computes the derivative of the root with respect to the constant.
    /// See [BlockEvaluator::with_derivatives_for].
    active: Vec<bool>,
    /// The values of each variable of the program.
    inputs: Vec<Input<F>>,
    /// For each selector of the program, the position of the selected
    /// entry for each sample, or the error of each embedding with the
    /// selector. See [Evaluator](crate::Evaluator).
    selectors: Vec<Result<Vec<u32>, ErrorKind>>,
    targets: Option<Vec<F>>,
    sample_count: usize,
    plan: Plan,
    /// The result of each uniform node for the constants of the pass.
    /// [NodeValue::NotReached] for each other node.
    uniform: Vec<NodeValue<F>>,
    /// For each uniform node, the derivative of the seed above it with
    /// respect to the node.
    scales: Vec<Option<F>>,
    /// The position of each constant in a seed that has an effect on the
    /// seed, and the derivative of the seed with respect to it. The items
    /// of one seed are adjacent.
    lists: Vec<(usize, F)>,
    /// For each node, the range of its items in `lists`. The range is
    /// empty for a node that is not a seed.
    list_of: Vec<Range<usize>>,
    /// The results of each node in [Plan::computed] for the block.
    buffers: Vec<Buffer<F>>,
    /// The derivative of the root with respect to each node in
    /// [Plan::wants] for each sample of the block. The derivative is zero
    /// for a sample for which the node has no effect on the root.
    sensitivities: Vec<Vec<F>>,
    /// Two buffers for the values of uniform operands.
    scratch: (Vec<F>, Vec<F>),
}

impl Program {
    /// Returns an evaluator of the program for blocks of samples of the
    /// batch. See [BlockEvaluator::new].
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, Pass, Program};
    /// let n: Node = "3 * x + 1".parse().unwrap();
    /// let batch = Batch::new([("x", vec![0.0, 2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut evaluator = program.block_evaluator::<f32>(&batch);
    /// let mut roots = Vec::new();
    /// evaluator
    ///     .run(&[3.0, 1.0], Pass::Forward, |block| {
    ///         roots.extend((0..block.len()).map(|row| block.root(row)));
    ///     })
    ///     .unwrap();
    /// assert_eq!(roots, vec![Some(1.0), Some(7.0)]);
    /// ```
    pub fn block_evaluator<F: Float>(&self, batch: &Batch) -> BlockEvaluator<'_, F> {
        BlockEvaluator::new(self, batch)
    }

    /// Returns an iterator over the identifiers of the nodes that are the
    /// variable `name`, in pre-order. The selector of an embedding is not
    /// a node.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::Program;
    /// let n: Node = "x * (y + x)".parse().unwrap();
    /// let program = Program::new(&n);
    /// let paths: Vec<Vec<usize>> = program
    ///     .variable_ids("x")
    ///     .map(|id| program.index().path(id).unwrap().iter().collect())
    ///     .collect();
    /// assert_eq!(paths, vec![vec![0], vec![1, 1]]);
    /// assert_eq!(program.variable_ids("z").count(), 0);
    /// ```
    pub fn variable_ids(&self, name: &str) -> impl Iterator<Item = NodeId> + '_ {
        let position = self.variables().position(|variable| variable == name);
        self.ops()
            .filter(move |(_, op)| matches!(op, Op::Var(p) if Some(*p) == position))
            .map(|(id, _)| id)
    }
}

impl<'a, F: Float> BlockEvaluator<'a, F> {
    /// Returns an evaluator of the program for the samples of the batch.
    /// The evaluator converts the columns of the batch to the float type
    /// one time. See [Program::evaluator] for the result of a variable or
    /// a selector that the batch does not have.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, BlockEvaluator, Program};
    /// let n: Node = "3 * x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let evaluator = BlockEvaluator::<f64>::new(&program, &batch);
    /// assert_eq!(evaluator.sample_count(), 2);
    /// ```
    pub fn new(program: &'a Program, batch: &Batch) -> Self {
        Self::with_sensitivities(program, batch, &[])
    }

    /// Returns an evaluator of the program for the samples of the batch.
    /// See [BlockEvaluator::new]. A backward pass also computes the
    /// derivative of the root with respect to each node in `nodes`, which
    /// [Block::sensitivities] returns. An identifier that the program does
    /// not have has no effect.
    ///
    /// [Program::variable_ids] gives the nodes of a variable. The
    /// derivative of the root with respect to a variable is the sum of the
    /// derivatives with respect to its nodes.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, BlockEvaluator, Pass, Program};
    /// let n: Node = "x * (y + x)".parse().unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0]), ("y", vec![5.0, 7.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let nodes: Vec<_> = program.variable_ids("x").collect();
    /// let mut evaluator = BlockEvaluator::<f64>::with_sensitivities(&program, &batch, &nodes);
    /// // The derivative of the root with respect to `x` for each sample.
    /// let mut by_x = vec![0.0; evaluator.sample_count()];
    /// evaluator
    ///     .run(&[], Pass::Backward, |block| {
    ///         for node in &nodes {
    ///             let sensitivities = block.sensitivities(*node).unwrap();
    ///             by_x[block.first_sample()..][..block.len()]
    ///                 .iter_mut()
    ///                 .zip(sensitivities)
    ///                 .for_each(|(sum, s)| *sum += s);
    ///         }
    ///     })
    ///     .unwrap();
    /// // The derivative is y + 2x.
    /// assert_eq!(by_x, vec![7.0, 11.0]);
    /// ```
    pub fn with_sensitivities(program: &'a Program, batch: &Batch, nodes: &[NodeId]) -> Self {
        let convert =
            |column: &[f64]| -> Vec<F> { column.iter().map(|x| F::from_f64(*x)).collect() };
        let inputs: Vec<Input<F>> = program
            .variables()
            .map(
                |name| match (batch.column(name), batch.category_positions(name)) {
                    (Some(floats), _) => {
                        let values = convert(floats);
                        let finite = values.iter().all(|x| x.is_finite());
                        Input::Real { values, finite }
                    }
                    (None, Some((_, positions))) => Input::Category(positions.to_vec()),
                    (None, None) => Input::Missing,
                },
            )
            .collect();
        let selectors: Vec<Result<Vec<u32>, ErrorKind>> = program
            .selectors()
            .map(|(name, ty)| match batch.category_positions(name) {
                Some((column_ty, positions)) if column_ty == ty => Ok(positions.to_vec()),
                _ if batch.has_column(name) => Err(ErrorKind::UnexpectedType),
                _ => Err(ErrorKind::UnknownIdent),
            })
            .collect();
        let active = vec![true; program.constant_ids().len()];
        let plan = Plan::new(program, &inputs, &selectors, nodes, &active);
        let count = program.index().node_count();
        Self {
            program,
            requested: nodes.to_vec(),
            active,
            inputs,
            selectors,
            targets: batch.targets().map(convert),
            sample_count: batch.sample_count(),
            plan,
            uniform: vec![NodeValue::NotReached; count],
            scales: vec![None; count],
            lists: Vec::new(),
            list_of: vec![0..0; count],
            buffers: vec![Buffer::default(); count],
            sensitivities: vec![Vec::new(); count],
            scratch: (Vec::new(), Vec::new()),
        }
    }

    /// Returns the evaluator with derivatives for the constants at
    /// `positions` only. A position is the position of a constant in
    /// [Program::constant_ids]. A position that the program does not have
    /// has no effect.
    ///
    /// A backward pass then computes no derivative of the root with
    /// respect to each other constant: [Block::derivatives] does not list
    /// it, and [Block::derivative_column] gives zero for it. The pass is
    /// faster, because it does not visit a subexpression with no constant
    /// at `positions`. For example, it computes no logarithm for the
    /// exponent of a power.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, Pass, Program};
    /// // The constants are 3 and the exponent 2.
    /// let n: Node = "3 * pow(x, 2)".parse().unwrap();
    /// let batch = Batch::new([("x", vec![2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut evaluator = program.block_evaluator::<f64>(&batch).with_derivatives_for([0]);
    /// evaluator
    ///     .run(&[3.0, 2.0], Pass::Backward, |block| {
    ///         let mut derivatives = Vec::new();
    ///         block.derivatives(0, &mut derivatives);
    ///         assert_eq!(derivatives, vec![(0, 4.0)]);
    ///     })
    ///     .unwrap();
    /// ```
    pub fn with_derivatives_for(mut self, positions: impl IntoIterator<Item = usize>) -> Self {
        self.active.fill(false);
        for position in positions {
            if let Some(active) = self.active.get_mut(position) {
                *active = true;
            }
        }
        self.plan = Plan::new(
            self.program,
            &self.inputs,
            &self.selectors,
            &self.requested,
            &self.active,
        );
        self
    }

    /// Returns the number of samples of the batch.
    pub fn sample_count(&self) -> usize {
        self.sample_count
    }

    /// Replaces the values of the variable `name` with `values`, which has
    /// one value for each sample. The next [BlockEvaluator::run] uses the
    /// new values. The evaluator keeps its buffers, so this is faster
    /// than a new evaluator for a new batch.
    ///
    /// A value that is NaN or infinite gives an [ErrorKind::Overflow]
    /// error for its sample.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, ColumnError, Pass, Program};
    /// let n: Node = "3 * x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut evaluator = program.block_evaluator::<f64>(&batch);
    /// evaluator.set_column("x", &[10.0, 20.0]).unwrap();
    /// let mut roots = Vec::new();
    /// evaluator
    ///     .run(&[3.0], Pass::Forward, |block| {
    ///         roots.extend((0..block.len()).map(|row| block.root(row)));
    ///     })
    ///     .unwrap();
    /// assert_eq!(roots, vec![Some(30.0), Some(60.0)]);
    /// assert_eq!(
    ///     evaluator.set_column("y", &[1.0, 2.0]),
    ///     Err(ColumnError::UnknownVariable("y".to_string()))
    /// );
    /// ```
    ///
    /// # Errors
    ///
    /// - [ColumnError::UnknownVariable] if the program has no variable
    ///   with the name.
    /// - [ColumnError::NoRealColumn] if the batch of the evaluator has no
    ///   column of real values for the variable.
    /// - [ColumnError::LengthMismatch] if the number of values is not the
    ///   number of samples.
    ///
    /// The evaluator does not change if there is an error.
    pub fn set_column(&mut self, name: &str, values: &[F]) -> Result<(), ColumnError> {
        let position = self
            .program
            .variables()
            .position(|variable| variable == name)
            .ok_or_else(|| ColumnError::UnknownVariable(name.to_string()))?;
        let Input::Real {
            values: column,
            finite,
        } = &mut self.inputs[position]
        else {
            return Err(ColumnError::NoRealColumn(name.to_string()));
        };
        if values.len() != column.len() {
            return Err(ColumnError::LengthMismatch {
                name: name.to_string(),
                expected: column.len(),
                found: values.len(),
            });
        }
        column.copy_from_slice(values);
        let was_finite = std::mem::replace(finite, values.iter().all(|x| x.is_finite()));
        // The plan has a buffer for a variable only if a value of the
        // variable is not finite.
        if was_finite != *finite {
            self.plan = Plan::new(
                self.program,
                &self.inputs,
                &self.selectors,
                &self.requested,
                &self.active,
            );
        }
        Ok(())
    }

    /// Evaluates the program for each sample, and calls `visit` with the
    /// results of each block of samples, in the order of the samples.
    /// `constants` has one value for each identifier in
    /// [Program::constant_ids]. A batch with no samples has no blocks.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, Pass, Program, ProgramError};
    /// let n: Node = "3 * x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut evaluator = program.block_evaluator::<f64>(&batch);
    /// let mut sum = 0.0;
    /// // The same evaluator evaluates the batch for each list of constants.
    /// for constants in [[3.0], [5.0]] {
    ///     evaluator
    ///         .run(&constants, Pass::Forward, |block| {
    ///             sum += (0..block.len()).filter_map(|row| block.root(row)).sum::<f64>();
    ///         })
    ///         .unwrap();
    /// }
    /// assert_eq!(sum, 24.0);
    /// assert_eq!(
    ///     evaluator.run(&[], Pass::Forward, |_| {}),
    ///     Err(ProgramError::ConstantCount { expected: 1, found: 0 })
    /// );
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [ProgramError::ConstantCount] if the number of constants is
    /// wrong. The evaluator then does not call `visit`.
    pub fn run(
        &mut self,
        constants: &[F],
        pass: Pass,
        visit: impl FnMut(&Block<'_, F>),
    ) -> Result<(), ProgramError> {
        let expected = self.program.constant_ids().len();
        if constants.len() != expected {
            return Err(ProgramError::ConstantCount {
                expected,
                found: constants.len(),
            });
        }
        self.each_block(constants, pass, visit);
        Ok(())
    }

    /// Evaluates the program for each sample, and calls `visit` with the
    /// results of each block. See [BlockEvaluator::run]. This is the
    /// function for a caller that has the constants of the program.
    ///
    /// # Panics
    ///
    /// Panics if the number of constants is wrong.
    pub(crate) fn each_block(
        &mut self,
        constants: &[F],
        pass: Pass,
        mut visit: impl FnMut(&Block<'_, F>),
    ) {
        assert_eq!(
            constants.len(),
            self.program.constant_ids().len(),
            "an evaluation needs one value for each constant of the program"
        );
        self.begin(constants, pass);
        let count = self.sample_count;
        (0..count)
            .step_by(BLOCK_SIZE)
            .map(|start| start..(start + BLOCK_SIZE).min(count))
            .for_each(|rows| {
                self.forward(rows.clone());
                if pass == Pass::Backward {
                    self.backward(rows.clone());
                }
                let root = self.values(rows.clone()).view(self.program.index().root());
                let sources = match pass {
                    Pass::Forward => Vec::new(),
                    Pass::Backward => self.sources(rows.clone()),
                };
                visit(&Block {
                    evaluator: self,
                    rows,
                    root,
                    sources,
                    pass,
                });
            });
    }

    /// Computes the results that are the same for each block: the result
    /// of each uniform node and, for a backward pass, the derivative of
    /// each seed with respect to its constants.
    fn begin(&mut self, constants: &[F], pass: Pass) {
        let index = self.program.index();
        // Reverse pre-order visits the operands of a node before the node.
        for id in self.plan.uniform_ids.iter().rev() {
            let children = index.children(*id);
            let operand = |position: usize| self.uniform[children[position].index()];
            self.uniform[id.index()] = match (self.program.op(*id), children) {
                (Op::Const(position), _) => finite(constants[position]),
                (Op::Bool(b), _) => NodeValue::Bool(b),
                (Op::Variant(position), _) => NodeValue::Variant(position),
                (Op::Var(_), _) => origin(ErrorKind::UnknownIdent),
                (Op::Unary(op), [_]) => unary(op, operand(0)),
                (Op::Binary(op), [_, _]) => binary(op, operand(0), operand(1)),
                (Op::Piecewise, operands) => piecewise_value(operands.len(), operand),
                (Op::Embed(selector), _) => origin(
                    self.selectors[selector]
                        .as_ref()
                        .err()
                        .copied()
                        .expect("a uniform embedding has no column for its selector"),
                ),
                (Op::Unary(_) | Op::Binary(_), _) => {
                    unreachable!(
                        "a program gives one operand to a unary operation and two to a binary"
                    )
                }
            };
        }
        if pass == Pass::Forward {
            return;
        }
        self.scales.fill(None);
        for seed in &self.plan.seeds {
            if matches!(self.uniform[seed.index()], NodeValue::Real(_)) {
                self.scales[seed.index()] = Some(F::ONE);
                // `Program::propagate` gives the entry of an embedding the
                // derivative of the embedding. The embedding is not
                // uniform, so it has no use for its item in `scales`. The
                // item holds the derivative of the seed with respect to
                // the seed.
                if let Some(embedding) = index
                    .parent(*seed)
                    .filter(|parent| matches!(self.program.op(*parent), Op::Embed(_)))
                {
                    self.scales[embedding.index()] = Some(F::ONE);
                }
            }
        }
        self.program.propagate(
            self.plan.uniform_ids.iter().copied(),
            &self.uniform,
            &mut self.scales,
        );
        self.lists.clear();
        // A node that was a seed of an earlier plan has no list.
        self.list_of.fill(0..0);
        for seed in &self.plan.seeds {
            let start = self.lists.len();
            let ids = self.program.constant_ids();
            self.lists.extend(
                self.plan.constants[seed.index()]
                    .clone()
                    .filter(|position| self.active[*position])
                    .filter_map(|position| {
                        self.scales[ids[position].index()]
                            .filter(|scale| *scale != F::ZERO)
                            .map(|scale| (position, scale))
                    }),
            );
            self.list_of[seed.index()] = start..self.lists.len();
        }
    }

    /// Returns the sources of the derivatives for the samples at `rows`,
    /// in pre-order. [BlockEvaluator::backward] must come first for the
    /// same samples.
    fn sources(&self, rows: Range<usize>) -> Vec<Source<'_, F>> {
        self.plan
            .emitters
            .iter()
            .map(|emitter| match *emitter {
                Emitter::Uniform(id) => Source::Uniform {
                    sensitivities: &self.sensitivities[id.index()],
                    list: &self.lists[self.list_of[id.index()].clone()],
                },
                Emitter::Embed(id, selector) => Source::Embed {
                    sensitivities: &self.sensitivities[id.index()],
                    positions: self.values(rows.clone()).positions(selector),
                    entries: self.program.index().children(id),
                },
            })
            .collect()
    }

    /// Returns the access to the results of the nodes for the block.
    fn values(&self, rows: Range<usize>) -> Values<'_, F> {
        Values {
            program: self.program,
            plan: &self.plan,
            inputs: &self.inputs,
            selectors: &self.selectors,
            uniform: &self.uniform,
            buffers: &self.buffers,
            rows,
        }
    }

    /// Computes the results of each node for the samples at `rows`.
    fn forward(&mut self, rows: Range<usize>) {
        // Reverse pre-order visits the operands of a node before the node.
        for id in self.plan.computed.iter().rev() {
            // The node writes to its buffer and reads the buffers of its
            // operands.
            let mut out = take(&mut self.buffers[id.index()]);
            out.kind = self.values(rows.clone()).eval(*id, &mut out);
            self.buffers[id.index()] = out;
        }
    }

    /// Computes the derivative of the root with respect to each node in
    /// [Plan::wants] for the samples at `rows`. [BlockEvaluator::forward]
    /// must come first for the same samples.
    fn backward(&mut self, rows: Range<usize>) {
        let len = rows.len();
        let index = self.program.index();
        let wants = &self.plan.wants;
        let values = Values {
            program: self.program,
            plan: &self.plan,
            inputs: &self.inputs,
            selectors: &self.selectors,
            uniform: &self.uniform,
            buffers: &self.buffers,
            rows: rows.clone(),
        };
        let sensitivities = &mut self.sensitivities;
        let (left, right) = (&mut self.scratch.0, &mut self.scratch.1);
        if wants[index.root().index()] {
            let seed = &mut sensitivities[index.root().index()];
            seed.clear();
            seed.resize(len, F::ONE);
        }
        // Replaces the derivatives of the node, if the backward pass
        // computes them.
        let write =
            |sensitivities: &mut Vec<Vec<F>>, id: NodeId, items: &mut dyn Iterator<Item = F>| {
                if wants[id.index()] {
                    let out = &mut sensitivities[id.index()];
                    out.clear();
                    out.extend(items);
                }
            };
        // Pre-order visits a node before its operands, so the parent of a
        // node wrote the derivatives of the node before the node reads
        // them.
        for id in self.plan.computed.iter().filter(|id| wants[id.index()]) {
            let mut own = take(&mut sensitivities[id.index()]);
            let value = values.view(*id);
            // A sample for which the node has no real value gives no
            // derivative to the operands of the node.
            match value {
                View::Reals(_) => {}
                View::Mixed(results) => own
                    .iter_mut()
                    .zip(results)
                    .filter(|(_, result)| !matches!(result, NodeValue::Real(_)))
                    .for_each(|(s, _)| *s = F::ZERO),
                _ => own.fill(F::ZERO),
            }
            let children = index.children(*id);
            match (self.program.op(*id), children) {
                (Op::Unary(op), [a]) => match values.view(*a) {
                    View::Reals(x) => {
                        let partial = |x: &F| match op {
                            UnaryOp::Negate => unary_partial(UnaryOp::Negate, *x),
                            UnaryOp::Abs => unary_partial(UnaryOp::Abs, *x),
                            UnaryOp::Sin => unary_partial(UnaryOp::Sin, *x),
                            UnaryOp::Cos => unary_partial(UnaryOp::Cos, *x),
                        };
                        write(
                            sensitivities,
                            *a,
                            &mut x.iter().zip(&own).map(|(x, s)| give(*s, Some(partial(x)))),
                        );
                    }
                    operand => write(
                        sensitivities,
                        *a,
                        &mut own.iter().enumerate().map(|(row, s)| {
                            give(*s, operand.get(row).real().map(|x| unary_partial(op, x)))
                        }),
                    ),
                },
                (Op::Binary(op), [a, b]) => {
                    let (x, y) = (values.view(*a), values.view(*b));
                    match (x.reals(), y.reals(), value) {
                        (Some(x), Some(y), View::Reals(v)) => {
                            let (mut for_a, mut for_b) = (
                                take(&mut sensitivities[a.index()]),
                                take(&mut sensitivities[b.index()]),
                            );
                            binary_backward(
                                op,
                                (x.column(left, len), y.column(right, len), v),
                                &own,
                                (
                                    wants[a.index()].then_some(&mut for_a),
                                    wants[b.index()].then_some(&mut for_b),
                                ),
                            );
                            sensitivities[a.index()] = for_a;
                            sensitivities[b.index()] = for_b;
                        }
                        _ => {
                            // The values of the operands and the node, if
                            // each of them is a real value.
                            let reals = |row: usize| {
                                Some((
                                    x.get(row).real()?,
                                    y.get(row).real()?,
                                    value.get(row).real()?,
                                ))
                            };
                            let rows = || own.iter().enumerate();
                            write(
                                sensitivities,
                                *a,
                                &mut rows().map(|(row, s)| {
                                    let partial =
                                        reals(row).and_then(|(x, y, v)| left_partial(op, x, y, v));
                                    give(*s, partial)
                                }),
                            );
                            write(
                                sensitivities,
                                *b,
                                &mut rows().map(|(row, s)| {
                                    let partial =
                                        reals(row).and_then(|(x, y, v)| right_partial(op, x, y, v));
                                    give(*s, partial)
                                }),
                            );
                        }
                    }
                }
                (Op::Piecewise, operands) => {
                    let views: Vec<View<'_, F>> =
                        operands.iter().map(|c| values.view(*c)).collect();
                    let selected: Vec<Option<usize>> = (0..len)
                        .map(|row| selected(views.len(), |operand| views[operand].get(row)))
                        .collect();
                    // The selected operand has the derivative of the
                    // piecewise function. It has a real value for each
                    // sample for which the piecewise function has one,
                    // and `own` is zero for each other sample.
                    for (position, operand) in operands.iter().enumerate() {
                        write(
                            sensitivities,
                            *operand,
                            &mut selected.iter().zip(&own).map(|(selection, s)| {
                                if *selection == Some(position) {
                                    *s
                                } else {
                                    F::ZERO
                                }
                            }),
                        );
                    }
                }
                (Op::Embed(selector), entries) => {
                    let positions = values.positions(selector);
                    // An entry that is not uniform has the derivative of
                    // the embedding for the samples that select it.
                    for (position, entry) in
                        entries.iter().enumerate().filter(|(_, e)| wants[e.index()])
                    {
                        write(
                            sensitivities,
                            *entry,
                            &mut positions.iter().zip(&own).map(|(selection, s)| {
                                // The cast is exact: a position fits in a
                                // `usize`.
                                if *selection as usize == position {
                                    *s
                                } else {
                                    F::ZERO
                                }
                            }),
                        );
                    }
                }
                _ => {}
            }
            sensitivities[id.index()] = own;
        }
    }
}

/// Returns the derivative that an operand gets from a node. `sensitivity`
/// is the derivative of the root with respect to the node, and `partial`
/// is the derivative of the node with respect to the operand. Returns zero
/// if there is no finite derivative.
#[inline]
fn give<F: Float>(sensitivity: F, partial: Option<F>) -> F {
    partial
        .map(|p| sensitivity * p)
        .filter(|s| s.is_finite())
        .unwrap_or(F::ZERO)
}

/// Writes the derivative of the root with respect to each operand of a
/// binary operation. `columns` holds the values of the left operand, the
/// right operand and the node. `own` holds the derivative of the root with
/// respect to the node. `outs` holds the buffer of each operand that
/// needs derivatives.
fn binary_backward<F: Float>(
    op: BinaryOp,
    columns: (&[F], &[F], &[F]),
    own: &[F],
    outs: (Option<&mut Vec<F>>, Option<&mut Vec<F>>),
) {
    /// Writes the derivatives. `left` and `right` return the partial
    /// derivative with respect to the left operand and the right operand,
    /// for the values of the two operands and the node. The function
    /// calls `left` or `right` only if that operand has a buffer.
    #[inline]
    fn run<F: Float>(
        (x, y, value): (&[F], &[F], &[F]),
        own: &[F],
        (for_a, for_b): (Option<&mut Vec<F>>, Option<&mut Vec<F>>),
        left: impl Fn(F, F, F) -> Option<F>,
        right: impl Fn(F, F, F) -> Option<F>,
    ) {
        let rows = || x.iter().zip(y).zip(value).zip(own);
        if let Some(out) = for_a {
            out.clear();
            out.extend(rows().map(|(((x, y), v), s)| give(*s, left(*x, *y, *v))));
        }
        if let Some(out) = for_b {
            out.clear();
            out.extend(rows().map(|(((x, y), v), s)| give(*s, right(*x, *y, *v))));
        }
    }
    /// Calls `run` with the partial derivatives of one operator. The
    /// closures give the operator as a constant, so each call has its own
    /// copy of the loops, with no branch for the operator. A call with
    /// the operator as an argument does not have this effect: the
    /// compiler joins the arms of the `match` to one call.
    macro_rules! run_for {
        ($op:expr) => {
            run(
                columns,
                own,
                outs,
                |x, y, v| left_partial($op, x, y, v),
                |x, y, v| right_partial($op, x, y, v),
            )
        };
    }
    match op {
        BinaryOp::Add => run_for!(BinaryOp::Add),
        BinaryOp::Sub => run_for!(BinaryOp::Sub),
        BinaryOp::Mul => run_for!(BinaryOp::Mul),
        BinaryOp::Div => run_for!(BinaryOp::Div),
        BinaryOp::Pow => run_for!(BinaryOp::Pow),
        BinaryOp::Root => run_for!(BinaryOp::Root),
        BinaryOp::Min => run_for!(BinaryOp::Min),
        BinaryOp::Max => run_for!(BinaryOp::Max),
        BinaryOp::Rem => run_for!(BinaryOp::Rem),
        // A comparison and `±` have no derivative.
        BinaryOp::Cmp(_) | BinaryOp::PlusOrMinus => run_for!(op),
    }
}

/// The access to the results of the nodes of a program for one block.
#[derive(Debug, Clone)]
struct Values<'e, F> {
    program: &'e Program,
    plan: &'e Plan,
    inputs: &'e [Input<F>],
    selectors: &'e [Result<Vec<u32>, ErrorKind>],
    uniform: &'e [NodeValue<F>],
    buffers: &'e [Buffer<F>],
    /// The samples of the block.
    rows: Range<usize>,
}

impl<'e, F: Float> Values<'e, F> {
    /// Returns the results of the node for the block. The node must be
    /// uniform, or the evaluation of the block must have computed it.
    fn view(&self, id: NodeId) -> View<'e, F> {
        if self.plan.uniform[id.index()] {
            return View::Uniform(self.uniform[id.index()]);
        }
        if let Op::Var(position) = self.program.op(id) {
            match &self.inputs[position] {
                Input::Real {
                    values,
                    finite: true,
                } => return View::Reals(&values[self.rows.clone()]),
                Input::Category(positions) => {
                    return View::Variants(&positions[self.rows.clone()]);
                }
                _ => {}
            }
        }
        let buffer = &self.buffers[id.index()];
        match buffer.kind {
            Kind::Reals => View::Reals(&buffer.reals),
            Kind::Bools => View::Bools(&buffer.bools),
            Kind::Mixed => View::Mixed(&buffer.mixed),
        }
    }

    /// Returns the position of the selected entry for each sample of the
    /// block.
    fn positions(&self, selector: usize) -> &'e [u32] {
        let positions = self.selectors[selector]
            .as_ref()
            .expect("an embedding with no column for its selector is uniform");
        &positions[self.rows.clone()]
    }

    /// Computes the results of the node for the block and writes them to
    /// `out`. Returns the buffer of `out` that holds the results. The
    /// evaluation of the block must have computed the operands of the
    /// node.
    fn eval(&self, id: NodeId, out: &mut Buffer<F>) -> Kind {
        let len = self.rows.len();
        match (self.program.op(id), self.program.index().children(id)) {
            (Op::Var(position), _) => {
                let Input::Real { values, .. } = &self.inputs[position] else {
                    unreachable!("only a variable with a real column needs a buffer")
                };
                // The column has a value that is not finite.
                let values = &values[self.rows.clone()];
                out.fill_rows(len, |row| finite(values[row]))
            }
            (Op::Unary(op), [a]) => unary_block(op, self.view(*a), len, out),
            (Op::Binary(op), [a, b]) => binary_block(op, self.view(*a), self.view(*b), len, out),
            (Op::Piecewise, operands) => {
                let views: Vec<View<'_, F>> = operands.iter().map(|c| self.view(*c)).collect();
                piecewise_block(&views, len, out)
            }
            (Op::Embed(selector), entries) => {
                let views: Vec<View<'_, F>> = entries.iter().map(|c| self.view(*c)).collect();
                embed_block(self.positions(selector), &views, out)
            }
            _ => unreachable!("a constant is uniform, and an operation has its operands"),
        }
    }

    /// Returns for each sample of the block true if the evaluation of the
    /// sample by [Evaluator](crate::Evaluator) reaches the node. Returns
    /// `None` if no sample reaches the node.
    fn reach(&self, id: NodeId) -> Option<Vec<bool>> {
        let index = self.program.index();
        let ancestors = || {
            std::iter::successors(Some(id), |child| index.parent(*child))
                .filter_map(|child| Some((child, index.parent(child)?)))
        };
        // An embedding with no column for its selector does not evaluate
        // its entries. The nodes below it have no results to read, so
        // this check comes first.
        let unreachable = ancestors().any(|(_, parent)| match self.program.op(parent) {
            Op::Embed(selector) => self.selectors[selector].is_err(),
            _ => false,
        });
        if unreachable {
            return None;
        }
        let mut mask = vec![true; self.rows.len()];
        for (child, parent) in ancestors() {
            let operands = index.children(parent);
            let position = operands
                .iter()
                .position(|operand| *operand == child)
                .expect("a node is an operand of its parent");
            match self.program.op(parent) {
                Op::Piecewise => {
                    let views: Vec<View<'_, F>> = operands.iter().map(|c| self.view(*c)).collect();
                    let is_condition = position % 2 == 1;
                    mask.iter_mut().enumerate().for_each(|(row, reached)| {
                        let get = |operand: usize| views[operand].get(row);
                        *reached &= if is_condition {
                            // A sample reaches a condition if each
                            // condition before it is false.
                            (1..position)
                                .step_by(2)
                                .all(|before| matches!(get(before), NodeValue::Bool(false)))
                        } else {
                            selected(views.len(), get) == Some(position)
                        };
                    });
                }
                Op::Embed(selector) => mask
                    .iter_mut()
                    .zip(self.positions(selector))
                    .for_each(|(reached, selection)| *reached &= *selection as usize == position),
                _ => {}
            }
        }
        Some(mask)
    }
}

/// Returns the result of a piecewise function with `count` operands: the
/// body and the condition of each branch, then the otherwise value. `get`
/// returns the result of the operand at a position. The first condition
/// that is true or has no boolean value gives the result.
fn piecewise_value<F: Float>(count: usize, get: impl Fn(usize) -> NodeValue<F>) -> NodeValue<F> {
    let otherwise = count.saturating_sub(1);
    (0..otherwise / 2)
        .find_map(|branch| match get(2 * branch + 1) {
            NodeValue::Bool(true) => Some(passed(get(2 * branch))),
            NodeValue::Bool(false) => None,
            NodeValue::Error { kind, .. } => Some(propagated(kind)),
            NodeValue::Real(_) | NodeValue::Variant(_) | NodeValue::NotReached => {
                Some(origin(ErrorKind::UnexpectedType))
            }
        })
        .unwrap_or_else(|| passed(get(otherwise)))
}

/// Returns the position of the operand that a piecewise function with
/// `count` operands selects. `get` returns the result of the operand at a
/// position. Returns `None` if the first condition that is not false has
/// no boolean value.
fn selected<F: Float>(count: usize, get: impl Fn(usize) -> NodeValue<F>) -> Option<usize> {
    let otherwise = count.saturating_sub(1);
    (0..otherwise / 2)
        .find_map(|branch| match get(2 * branch + 1) {
            NodeValue::Bool(true) => Some(Some(2 * branch)),
            NodeValue::Bool(false) => None,
            _ => Some(None),
        })
        .unwrap_or(Some(otherwise))
}

/// Computes a unary operation for a block. Returns the buffer of `out`
/// that holds the results.
fn unary_block<F: Float>(op: UnaryOp, a: View<'_, F>, len: usize, out: &mut Buffer<F>) -> Kind {
    match (op, a) {
        (UnaryOp::Negate, View::Reals(x)) => {
            out.reals.clear();
            out.reals.extend(x.iter().map(|x| -*x));
            Kind::Reals
        }
        (UnaryOp::Abs, View::Reals(x)) => {
            out.reals.clear();
            out.reals.extend(x.iter().map(|x| x.abs()));
            Kind::Reals
        }
        (UnaryOp::Sin, View::Reals(x)) => {
            out.reals.clear();
            out.reals.extend(x.iter().map(|x| x.sin()));
            Kind::Reals
        }
        (UnaryOp::Cos, View::Reals(x)) => {
            out.reals.clear();
            out.reals.extend(x.iter().map(|x| x.cos()));
            Kind::Reals
        }
        (UnaryOp::Negate, View::Bools(b)) => {
            out.bools.clear();
            out.bools.extend(b.iter().map(|b| !*b));
            Kind::Bools
        }
        _ => out.fill_rows(len, |row| unary(op, a.get(row))),
    }
}

/// Computes a binary operation for a block. Returns the buffer of `out`
/// that holds the results.
fn binary_block<F: Float>(
    op: BinaryOp,
    a: View<'_, F>,
    b: View<'_, F>,
    len: usize,
    out: &mut Buffer<F>,
) -> Kind {
    let reals = a.reals().zip(b.reals());
    let bools = a.bools().zip(b.bools());
    let kind = match (op, reals, bools) {
        // `±` has an error for each sample.
        (BinaryOp::PlusOrMinus, _, _) => None,
        (BinaryOp::Cmp(cmp), Some((x, y)), _) => {
            compare_block(cmp, x, y, len, &mut out.bools);
            Some(Kind::Bools)
        }
        (BinaryOp::Cmp(cmp), _, Some((x, y))) => {
            compare_block(cmp, x, y, len, &mut out.bools);
            Some(Kind::Bools)
        }
        (op, Some((x, y)), _) => {
            arithmetic_block(op, x, y, len, &mut out.reals).then_some(Kind::Reals)
        }
        _ => None,
    };
    // A block in which a sample has an error computes each sample again
    // with the function for one sample, which gives the kind of each
    // error.
    kind.unwrap_or_else(|| out.fill_rows(len, |row| binary(op, a.get(row), b.get(row))))
}

/// Writes the result of a comparison for each sample to `out`.
fn compare_block<T: PartialOrd + Copy>(
    op: CmpOp,
    x: Operand<'_, T>,
    y: Operand<'_, T>,
    len: usize,
    out: &mut Vec<bool>,
) {
    // Each arm gives the operator as a constant, so the loop of the arm
    // has no branch for the operator.
    match op {
        CmpOp::Equals => zip_into(x, y, len, out, |x, y| compare(CmpOp::Equals, x, y)),
        CmpOp::LessThan(false) => {
            zip_into(x, y, len, out, |x, y| compare(CmpOp::LessThan(false), x, y));
        }
        CmpOp::LessThan(true) => {
            zip_into(x, y, len, out, |x, y| compare(CmpOp::LessThan(true), x, y));
        }
        CmpOp::GreaterThan(false) => {
            zip_into(x, y, len, out, |x, y| {
                compare(CmpOp::GreaterThan(false), x, y)
            });
        }
        CmpOp::GreaterThan(true) => {
            zip_into(x, y, len, out, |x, y| {
                compare(CmpOp::GreaterThan(true), x, y)
            });
        }
    }
}

/// Writes the result of an arithmetic operation for each sample to `out`.
/// Returns true if each result is a finite number. If a result is not,
/// the content of `out` has no use.
fn arithmetic_block<F: Float>(
    op: BinaryOp,
    x: Operand<'_, F>,
    y: Operand<'_, F>,
    len: usize,
    out: &mut Vec<F>,
) -> bool {
    // An error becomes NaN, which the check for finite results finds.
    let nan = F::from_f64(f64::NAN);
    let value = |result: Result<F, ErrorKind>| result.unwrap_or(nan);
    // Each arm gives the operator as a constant, so the loop of the arm
    // has no branch for the operator.
    match op {
        BinaryOp::Add => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Add, x, y))
        }),
        BinaryOp::Sub => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Sub, x, y))
        }),
        BinaryOp::Mul => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Mul, x, y))
        }),
        BinaryOp::Div => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Div, x, y))
        }),
        BinaryOp::Min => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Min, x, y))
        }),
        BinaryOp::Max => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Max, x, y))
        }),
        BinaryOp::Rem => zip_into(x, y, len, out, |x, y| {
            value(arithmetic(BinaryOp::Rem, x, y))
        }),
        op => zip_into(x, y, len, out, |x, y| value(arithmetic(op, x, y))),
    }
    // The fold has no early exit, so the loop has no branch.
    out.iter().fold(true, |ok, value| ok & value.is_finite())
}

/// Computes a piecewise function for a block. `views` holds the results of
/// the body and the condition of each branch, then of the otherwise
/// value. Returns the buffer of `out` that holds the results.
fn piecewise_block<F: Float>(views: &[View<'_, F>], len: usize, out: &mut Buffer<F>) -> Kind {
    let (otherwise, branches) = views
        .split_last()
        .expect("a piecewise function has an otherwise value");
    let branches = branches.as_chunks::<2>().0;
    let conditions: Option<Vec<Operand<'_, bool>>> = branches
        .iter()
        .map(|[_, condition]| condition.bools())
        .collect();
    // With boolean conditions and bodies of one type, no sample has an
    // error, and a loop with no branches selects the values.
    let kind = conditions.and_then(|conditions| {
        let reals: Option<Vec<Operand<'_, F>>> =
            branches.iter().map(|[body, _]| body.reals()).collect();
        let bools: Option<Vec<Operand<'_, bool>>> =
            branches.iter().map(|[body, _]| body.bools()).collect();
        match (reals.zip(otherwise.reals()), bools.zip(otherwise.bools())) {
            (Some((bodies, otherwise)), _) => {
                select_into(
                    &mut out.reals,
                    otherwise,
                    bodies.into_iter().zip(conditions),
                    len,
                );
                Some(Kind::Reals)
            }
            (None, Some((bodies, otherwise))) => {
                select_into(
                    &mut out.bools,
                    otherwise,
                    bodies.into_iter().zip(conditions),
                    len,
                );
                Some(Kind::Bools)
            }
            (None, None) => None,
        }
    });
    kind.unwrap_or_else(|| {
        out.fill_rows(len, |row| {
            piecewise_value(views.len(), |operand| views[operand].get(row))
        })
    })
}

/// Replaces the content of `out` with the value of the first branch with
/// a true condition for each sample, or with the otherwise value.
/// `branches` holds the body and the condition of each branch.
fn select_into<'a, T: Copy + 'a>(
    out: &mut Vec<T>,
    otherwise: Operand<'a, T>,
    branches: impl DoubleEndedIterator<Item = (Operand<'a, T>, Operand<'a, bool>)>,
    len: usize,
) {
    out.clear();
    match otherwise {
        Operand::Uniform(value) => out.resize(len, value),
        Operand::Column(values) => out.extend_from_slice(values),
    }
    // A branch replaces the values of the branches after it, so the loop
    // goes from the last branch to the first.
    for (body, condition) in branches.rev() {
        match (body, condition) {
            (_, Operand::Uniform(false)) => {}
            (Operand::Uniform(value), Operand::Uniform(true)) => out.fill(value),
            (Operand::Column(values), Operand::Uniform(true)) => out.copy_from_slice(values),
            (Operand::Uniform(value), Operand::Column(conditions)) => out
                .iter_mut()
                .zip(conditions)
                .for_each(|(o, c)| *o = if *c { value } else { *o }),
            (Operand::Column(values), Operand::Column(conditions)) => out
                .iter_mut()
                .zip(values)
                .zip(conditions)
                .for_each(|((o, v), c)| *o = if *c { *v } else { *o }),
        }
    }
}

/// Computes an embedding for a block. `positions` holds the position of
/// the selected entry for each sample, and `views` the results of each
/// entry. Returns the buffer of `out` that holds the results.
fn embed_block<F: Float>(positions: &[u32], views: &[View<'_, F>], out: &mut Buffer<F>) -> Kind {
    // The cast is exact: a position fits in a `usize`.
    let entry = |row: usize| views[positions[row] as usize].get(row);
    out.reals.clear();
    out.reals
        .extend((0..positions.len()).map_while(|row| entry(row).real()));
    if out.reals.len() == positions.len() {
        Kind::Reals
    } else {
        out.fill_rows(positions.len(), |row| passed(entry(row)))
    }
}

/// The results of a [BlockEvaluator] for one block of samples. A row is
/// the position of a sample in the block. The sample at `row` is the
/// sample at `first_sample() + row` of the batch.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{Batch, Pass, Program};
/// let n: Node = "3 * x".parse().unwrap();
/// let batch = Batch::new([("x", vec![1.0, 2.0])])
///     .unwrap()
///     .with_targets(vec![4.0, 4.0])
///     .unwrap();
/// let program = Program::new(&n);
/// let mut evaluator = program.block_evaluator::<f64>(&batch);
/// evaluator
///     .run(&[3.0], Pass::Backward, |block| {
///         assert_eq!((block.first_sample(), block.len()), (0, 2));
///         assert_eq!(block.root(1), Some(6.0));
///         assert_eq!(block.residual(1), Some(-2.0));
///         let mut derivatives = Vec::new();
///         block.derivatives(1, &mut derivatives);
///         assert_eq!(derivatives, vec![(0, 2.0)]);
///     })
///     .unwrap();
/// ```
#[derive(Debug)]
pub struct Block<'e, F> {
    evaluator: &'e BlockEvaluator<'e, F>,
    rows: Range<usize>,
    /// The results of the root.
    root: View<'e, F>,
    /// The sources of the derivatives, in pre-order. Empty for a pass
    /// that is not [Pass::Backward].
    sources: Vec<Source<'e, F>>,
    pass: Pass,
}

/// An [Emitter] with its data for one block.
#[derive(Debug, Clone, Copy)]
enum Source<'e, F> {
    /// A uniform node.
    Uniform {
        /// The derivative of the root with respect to the node for each
        /// sample.
        sensitivities: &'e [F],
        /// The position of each constant in the node that has an effect
        /// on it, and the derivative of the node with respect to it.
        list: &'e [(usize, F)],
    },
    /// An embedding.
    Embed {
        /// The derivative of the root with respect to the embedding for
        /// each sample.
        sensitivities: &'e [F],
        /// The position of the selected entry for each sample.
        positions: &'e [u32],
        entries: &'e [NodeId],
    },
}

// A block has one sample or more, so `is_empty` has no use.
#[allow(clippy::len_without_is_empty)]
impl<F: Float> Block<'_, F> {
    /// Returns the number of samples of the block. The number is not
    /// zero.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Returns the position in the batch of the first sample of the
    /// block.
    pub fn first_sample(&self) -> usize {
        self.rows.start
    }

    /// Returns the value of the node for the sample at `row`. Returns
    /// `None` if the node has no real value, or if the evaluation does not
    /// compute the node: an embedding above it has no column for its
    /// selector.
    ///
    /// For a sample that does not reach the node, the result is the value
    /// of the subexpression for the sample or `None`.
    pub(crate) fn real(&self, id: NodeId, row: usize) -> Option<F> {
        let evaluator = self.evaluator;
        evaluator.plan.evaluated[id.index()]
            .then(|| evaluator.values(self.rows.clone()).view(id).get(row).real())
            .flatten()
    }

    /// Returns the derivative of the root with respect to the node for
    /// each sample of the block. The derivative is zero for a sample for
    /// which the node has no effect on the root. The item of a sample for
    /// which the root has no real value has no meaning. Returns `None` if the
    /// pass is not [Pass::Backward], or if the backward pass does not
    /// write the derivative for each sample:
    ///
    /// - the node, and each node below it, was not given to
    ///   [BlockEvaluator::with_sensitivities],
    /// - the node changes the root only through a condition,
    /// - the parent of the node has no variable of the batch in its
    ///   subexpressions, so it has the same value for each sample. The
    ///   derivative with respect to the node is then the derivative with
    ///   respect to the highest node above it that has the same value for
    ///   each sample, times one number for the batch,
    /// - the program has no node with the identifier.
    ///
    /// See [BlockEvaluator::with_sensitivities] for an example.
    pub fn sensitivities(&self, id: NodeId) -> Option<&[F]> {
        let evaluator = self.evaluator;
        let requested = evaluator.plan.columns.get(id.index()).copied();
        (self.pass == Pass::Backward && requested == Some(true))
            .then(|| evaluator.sensitivities[id.index()].as_slice())
    }

    /// Returns the value of the root for the sample at `row`, or `None`
    /// if the root has no real value.
    ///
    /// # Panics
    ///
    /// Panics if the block has no sample at `row`.
    #[inline]
    pub fn root(&self, row: usize) -> Option<F> {
        self.root.get(row).real()
    }

    /// Returns the result of the root for the sample at `row`. The result
    /// gives the kind of the error of a sample with no value.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, ErrorKind, NodeValue, Pass, Program};
    /// let n: Node = "1 / x".parse().unwrap();
    /// let batch = Batch::new([("x", vec![0.0, 2.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut results = Vec::new();
    /// program
    ///     .block_evaluator::<f64>(&batch)
    ///     .run(&[1.0], Pass::Forward, |block| {
    ///         results.extend((0..block.len()).map(|row| block.result(row)));
    ///     })
    ///     .unwrap();
    /// let error = NodeValue::Error { kind: ErrorKind::DivByZero, origin: true };
    /// assert_eq!(results, vec![error, NodeValue::Real(0.5)]);
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the block has no sample at `row`.
    #[inline]
    pub fn result(&self, row: usize) -> NodeValue<F> {
        self.root.get(row)
    }

    /// Returns the target minus the value of the root for the sample at
    /// `row`. Returns `None` if the batch has no targets or the root has
    /// no real value.
    ///
    /// # Panics
    ///
    /// Panics if the block has no sample at `row`.
    #[inline]
    pub fn residual(&self, row: usize) -> Option<F> {
        let target = self.evaluator.targets.as_deref()?[self.rows.start + row];
        self.root(row).map(|value| target - value)
    }

    /// Appends to `out` the position of each constant that has an effect
    /// on the sample at `row` in the constants of the program, and the
    /// derivative of the root with respect to it. The constants are in
    /// pre-order. A constant that is not in the list has a derivative of
    /// zero. The function does not remove the content of `out`, so one
    /// buffer can hold the derivatives of many samples. The list has only
    /// the constants of [BlockEvaluator::with_derivatives_for], if the
    /// evaluator has them.
    ///
    /// Appends nothing if the pass is not [Pass::Backward], or if the root
    /// has no real value for the sample.
    ///
    /// # Panics
    ///
    /// Panics if the block has no sample at `row`.
    pub fn derivatives(&self, row: usize, out: &mut Vec<(usize, F)>) {
        // The loops append to `out` at each step. They run for each
        // sample, and they are faster than a chain of iterators here.
        for source in &self.sources {
            let (sensitivity, list) = match *source {
                Source::Uniform {
                    sensitivities,
                    list,
                } => (sensitivities[row], list),
                Source::Embed {
                    sensitivities,
                    positions,
                    entries,
                } => {
                    // The cast is exact: a position fits in a `usize`.
                    let entry = entries[positions[row] as usize];
                    let evaluator = self.evaluator;
                    (
                        sensitivities[row],
                        &evaluator.lists[evaluator.list_of[entry.index()].clone()],
                    )
                }
            };
            if sensitivity == F::ZERO {
                continue;
            }
            for (position, scale) in list {
                let derivative = sensitivity * *scale;
                if derivative.is_finite() && derivative != F::ZERO {
                    out.push((*position, derivative));
                }
            }
        }
    }

    /// Replaces the content of `out` with the derivative of the root with
    /// respect to one constant for each sample of the block, in the order
    /// of the samples. `position` is the position of the constant in
    /// [Program::constant_ids].
    ///
    /// The derivative is zero for a sample on which the constant has no
    /// effect, for a sample for which the root has no real value, and for
    /// a derivative that is not finite. Each derivative is zero if the
    /// pass is not [Pass::Backward], if the program has no constant at
    /// `position`, or if [BlockEvaluator::with_derivatives_for] did not
    /// get the position.
    ///
    /// The values agree with [Block::derivatives]. A caller that needs the
    /// derivatives of few constants for each sample of the block reads
    /// one column for each constant, with no list for each sample. For
    /// the entries of an embedding, [Block::derivatives] is faster: a
    /// sample selects one entry, so most items of each column are zero.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{Batch, Pass, Program};
    /// let n: Node = "3 * x + 1".parse().unwrap();
    /// let batch = Batch::new([("x", vec![2.0, 5.0])]).unwrap();
    /// let program = Program::new(&n);
    /// let mut column = Vec::new();
    /// program
    ///     .block_evaluator::<f64>(&batch)
    ///     .run(&[3.0, 1.0], Pass::Backward, |block| {
    ///         block.derivative_column(0, &mut column);
    ///         assert_eq!(column, vec![2.0, 5.0]);
    ///         block.derivative_column(1, &mut column);
    ///         assert_eq!(column, vec![1.0, 1.0]);
    ///     })
    ///     .unwrap();
    /// ```
    pub fn derivative_column(&self, position: usize, out: &mut Vec<F>) {
        out.clear();
        out.resize(self.len(), F::ZERO);
        // Returns the derivative, or zero if it is not finite.
        let finite = |derivative: F| {
            if derivative.is_finite() {
                derivative
            } else {
                F::ZERO
            }
        };
        // Returns the derivative of the node of the list with respect to
        // the constant, if the list has the constant.
        let scale_in = |list: &[(usize, F)]| {
            list.iter()
                .find(|(constant, _)| *constant == position)
                .map(|(_, scale)| *scale)
        };
        // The loops write to `out` at each step. One source has the
        // constant, so each sample gets one value.
        for source in &self.sources {
            match *source {
                Source::Uniform {
                    sensitivities,
                    list,
                } => {
                    if let Some(scale) = scale_in(list) {
                        out.iter_mut()
                            .zip(sensitivities)
                            .for_each(|(o, s)| *o = finite(*s * scale));
                    }
                }
                Source::Embed {
                    sensitivities,
                    positions,
                    entries,
                } => {
                    let evaluator = self.evaluator;
                    let entry = entries.iter().enumerate().find_map(|(entry, id)| {
                        scale_in(&evaluator.lists[evaluator.list_of[id.index()].clone()])
                            .map(|scale| (entry, scale))
                    });
                    if let Some((entry, scale)) = entry {
                        out.iter_mut()
                            .zip(sensitivities)
                            .zip(positions)
                            // The cast is exact: a position fits in a
                            // `usize`.
                            .filter(|(_, selection)| **selection as usize == entry)
                            .for_each(|((o, s), _)| *o = finite(*s * scale));
                    }
                }
            }
        }
    }

    /// Replaces the content of `out` with the margin of the comparison
    /// for each sample of the block: the left operand minus the right
    /// operand. The margin is `None` for a sample that does not evaluate
    /// the comparison, and for operands that are not two real values.
    pub(crate) fn margins(&self, comparison: NodeId, out: &mut Vec<Option<F>>) {
        let values = self.evaluator.values(self.rows.clone());
        out.clear();
        let operands = self.evaluator.program.index().children(comparison);
        match (operands, values.reach(comparison)) {
            ([a, b], Some(reached)) => {
                let (lhs, rhs) = (values.view(*a), values.view(*b));
                out.extend(reached.iter().enumerate().map(|(row, reached)| {
                    lhs.get(row)
                        .real()
                        .zip(rhs.get(row).real())
                        .filter(|_| *reached)
                        .map(|(x, y)| x - y)
                }));
            }
            _ => out.resize(self.len(), None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use minicas_core::EnumTy;
    use minicas_core::ast::Node;

    /// The results of one sample: the value of the root, the residual,
    /// the margin of each comparison and the derivative of the root with
    /// respect to each constant that has an effect.
    type Sample<F> = (Option<F>, Option<F>, Vec<Option<F>>, Vec<(usize, F)>);

    /// A generator of numbers that gives the same sequence for each run.
    struct Random(u64);

    impl Random {
        /// Returns a number that is less than `bound`.
        fn below(&mut self, bound: usize) -> usize {
            // The constants of the linear congruential generator of Knuth.
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((self.0 >> 33) as usize) % bound
        }

        /// Returns one of the items.
        fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
            items[self.below(items.len())]
        }

        /// Returns a number in the range from `low` to `high`.
        fn real(&mut self, low: f64, high: f64) -> f64 {
            low + (high - low) * self.below(1 << 20) as f64 / f64::from(1 << 20)
        }

        /// Returns the text of an expression with real values. The
        /// expression has at most `depth` levels of operations.
        fn expr(&mut self, depth: usize) -> String {
            if depth == 0 {
                return self
                    .pick(&["x", "y", "g", "big", "2", "0.5", "3", "0", "missing"])
                    .to_string();
            }
            let operand = |random: &mut Self| random.expr(depth - 1);
            let (a, b, c) = (operand(self), operand(self), operand(self));
            match self.below(17) {
                0 => format!("({a} + {b})"),
                1 => format!("({a} - {b})"),
                2 | 3 => format!("({a} * {b})"),
                4 => format!("({a} / {b})"),
                5 => format!("pow({a}, {})", self.pick(&["2", "3", "-1", "0.5", "y"])),
                6 => format!("root({a}, {})", self.pick(&["2", "3", "-2", "0"])),
                7 => format!("|{a}|"),
                8 => format!("-({a})"),
                9 => format!("min({a}, {b})"),
                10 => format!("max({a}, {b})"),
                11 => format!("s[A: {a}, B: {b}, C: {c}]"),
                12 => format!("({a} ± {b})"),
                13 => format!("sin({a})"),
                14 => format!("cos({a})"),
                15 => format!("rem({a}, {})", self.pick(&["2", "0.5", "-3", "0", "y"])),
                _ => {
                    let first = self.condition(depth - 1);
                    let second = self.condition(depth - 1);
                    format!("{{{a} if {first}; {b} if {second}; otherwise {c}}}")
                }
            }
        }

        /// Returns the text of a condition.
        fn condition(&mut self, depth: usize) -> String {
            let (a, b) = (self.expr(depth), self.expr(depth));
            let op = self.pick(&["<", "<=", ">", ">=", "=="]);
            format!("{a} {op} {b}")
        }
    }

    /// Returns a batch with more samples than one block. `x` and `y` are
    /// real, `g` holds integers and some of them are zero, and `big`
    /// holds numbers that are too large for an `f32`. `s` and `t` hold
    /// variants of two different types.
    fn batch() -> Batch {
        let count = BLOCK_SIZE + 190;
        let mut random = Random(7);
        let mut column = |low: f64, high: f64| -> Vec<f64> {
            (0..count).map(|_| random.real(low, high)).collect()
        };
        let (x, y, targets) = (column(-2.0, 2.0), column(0.5, 4.0), column(-1.0, 1.0));
        let g: Vec<f64> = column(-3.0, 3.0).into_iter().map(f64::round).collect();
        let big: Vec<f64> = column(1.0, 2.0).into_iter().map(|v| v * 1e200).collect();
        let ty = EnumTy::new(["A", "B", "C"]).unwrap();
        let other = EnumTy::new(["P", "Q"]).unwrap();
        Batch::new([("x", x), ("y", y), ("g", g), ("big", big)])
            .unwrap()
            .with_categories(
                "s",
                ty.clone(),
                (0..count).map(|i| ty.variant_at((i * 7) % 3).unwrap()),
            )
            .unwrap()
            .with_categories(
                "t",
                other.clone(),
                (0..count).map(|i| other.variant_at(i % 2).unwrap()),
            )
            .unwrap()
            .with_targets(targets)
            .unwrap()
    }

    /// Returns the identifier of each comparison of the program.
    fn comparisons(program: &Program) -> Vec<NodeId> {
        program
            .ops()
            .filter(|(_, op)| matches!(op, Op::Binary(BinaryOp::Cmp(_))))
            .map(|(id, _)| id)
            .collect()
    }

    /// Returns the results of each sample from the evaluator for one
    /// sample.
    fn by_sample<F: Float>(n: &Node, batch: &Batch) -> Vec<Sample<F>> {
        let program = Program::new(n);
        let constants: Vec<F> = program.constants(n).unwrap();
        let comparisons = comparisons(&program);
        let mut evaluator = program.evaluator::<F>(batch);
        (0..batch.sample_count())
            .map(|row| {
                let forward = evaluator.forward(row, &constants).unwrap();
                let margins = comparisons.iter().map(|id| forward.margin(*id)).collect();
                let root = forward.root().real();
                let backward = forward.backward();
                let derivatives = backward
                    .reached()
                    .filter_map(|id| {
                        let Op::Const(position) = program.op(id) else {
                            return None;
                        };
                        let derivative = backward.sensitivity(id)?;
                        (derivative != F::ZERO).then_some((position, derivative))
                    })
                    .collect();
                (root, backward.residual(), margins, derivatives)
            })
            .collect()
    }

    /// Returns the results of each sample from the evaluator for blocks.
    fn by_block<F: Float>(n: &Node, batch: &Batch) -> Vec<Sample<F>> {
        let program = Program::new(n);
        let constants: Vec<F> = program.constants(n).unwrap();
        let comparisons = comparisons(&program);
        let mut evaluator = BlockEvaluator::<F>::new(&program, batch);
        let mut samples = Vec::new();
        evaluator.each_block(&constants, Pass::Backward, |block| {
            let columns: Vec<Vec<Option<F>>> = comparisons
                .iter()
                .map(|id| {
                    let mut column = Vec::new();
                    block.margins(*id, &mut column);
                    column
                })
                .collect();
            samples.extend((0..block.len()).map(|row| {
                let mut derivatives = Vec::new();
                block.derivatives(row, &mut derivatives);
                (
                    block.root(row),
                    block.residual(row),
                    columns.iter().map(|column| column[row]).collect(),
                    derivatives,
                )
            }));
        });
        // A forward pass gives the same values of the root.
        let mut roots = Vec::new();
        evaluator.each_block(&constants, Pass::Forward, |block| {
            roots.extend((0..block.len()).map(|row| block.root(row)));
        });
        assert_eq!(roots, samples.iter().map(|s| s.0).collect::<Vec<_>>());
        samples
    }

    /// Asserts that the two evaluators give the same results for the
    /// expression. Two derivatives can differ by the rounding error of a
    /// product.
    fn assert_agrees<F: Float>(expr: &str, batch: &Batch) {
        let n: Node = expr.parse().unwrap_or_else(|e| panic!("{expr}: {e:?}"));
        let (expected, found) = (by_sample::<F>(&n, batch), by_block::<F>(&n, batch));
        assert_eq!(expected.len(), found.len(), "{expr}");
        expected
            .iter()
            .zip(&found)
            .enumerate()
            .for_each(|(row, (a, b))| {
                assert_eq!((a.0, a.1, &a.2), (b.0, b.1, &b.2), "{expr}, sample {row}");
                let positions = |s: &Sample<F>| s.3.iter().map(|d| d.0).collect::<Vec<_>>();
                assert_eq!(
                    positions(a),
                    positions(b),
                    "{expr}, sample {row}: {a:?} {b:?}"
                );
                a.3.iter().zip(&b.3).for_each(|((_, x), (_, y))| {
                    let (x, y) = (x.to_f64(), y.to_f64());
                    assert!(
                        (x - y).abs() <= 8.0 * F::EPSILON * x.abs(),
                        "{expr}, sample {row}: derivative {x} and {y}"
                    );
                });
            });
    }

    const EXPRESSIONS: &[&str] = &[
        "x",
        "3",
        "2 * 3 + 1",
        "missing",
        "x + missing * 2",
        "3 * pow(x, 2) + 2 * x * y - 0.5 * y + 1",
        "(2 * x + 1) / (pow(y, 2) + 3) + 0.25 * y",
        "x * (2 * (3 * 5)) + (1 + 2) * y",
        "x * -3 + -(2 * y)",
        "|x| * 2 + |y - 2| * 3",
        "sin(x) * 2 + cos(3 * y) * 0.5",
        "sin(2 * cos(x) + y) / g",
        "cos(x < y)",
        "rem(x, 0.5) * 2 + rem(3 * y, x) * 0.5",
        "rem(x, g) + rem(-x, -0.75)",
        "min(x, 0.5) * 2 + max(y, 2 * x) * 3",
        "sqrt(y) * 2 + root(x, 3) * 5",
        "root(x, 2) * 3",
        "pow(x, -1) * 2",
        "pow(y, x)",
        "1 / g",
        "2 * y / g + 3",
        "x * big",
        "x ± 2",
        "(x ± 2) + 1 / g",
        "1 / g + (x ± 2)",
        "{2 * x + 1 if x < 0.5; 3 * y - x if y > 2; otherwise x * y}",
        "{2 * y / g if |g| > 0; otherwise 1} + 0.5 * x",
        "{2 * y / g if g > 0; 5 if 1 / g > 0; otherwise 3 * x}",
        "{1 if x; otherwise 2}",
        "{1 if x < 0; 2 if s; otherwise 3 * x}",
        "{{2 * x if y > 2; otherwise 3} if x < 0; 4 * y if x < 1; otherwise 5}",
        "{2 if 3 < 4; otherwise 5} * x",
        "{2 * x if 3 > 4; 7 * y if 1 / 0 > 2; otherwise 5}",
        "{x < 1 if y > 2; otherwise x > 0}",
        "{2 if {x < 1 if y > 2; otherwise x > 0}; otherwise 3 * x}",
        "{2 * x if -(x < 0); otherwise 3}",
        "s[A: 1, B: 2, C: 3] * x",
        "s[A: -1, B: 2 * 3, C: 1 / 0] * x + 0.5",
        "s[A: 2 * x, B: 5, C: y / g] + 1",
        "s[A: {2 if x < 0; otherwise 3 * y}, B: 5, C: 4 * x]",
        "{s[A: 1, B: 2, C: 3] * x if x < 1; otherwise 4}",
        "t[A: 1, B: 2, C: 3] * x",
        "nothing[A: 1, B: 2 * x, C: {1 if x < 0; otherwise 2}] * x",
        "x[A: 1, B: 2, C: 3] + 1",
        "s",
        "s + 1",
        "|x < y|",
        "(x < y) + 2",
        "2 * x < 3 * y",
        "s[A: 1, B: 2, C: 3] < x",
    ];

    #[test]
    fn block_evaluation_agrees_with_the_evaluation_of_each_sample() {
        let batch = batch();
        EXPRESSIONS
            .iter()
            .for_each(|expr| assert_agrees::<f64>(expr, &batch));
    }

    #[test]
    fn single_precision_block_evaluation_agrees() {
        // `big` has values that are too large for an `f32`.
        let batch = batch();
        EXPRESSIONS
            .iter()
            .for_each(|expr| assert_agrees::<f32>(expr, &batch));
    }

    #[test]
    fn block_evaluation_agrees_for_random_expressions() {
        let batch = batch();
        let mut random = Random(11);
        (0..400).for_each(|i| {
            let expr = random.expr(1 + i % 3);
            assert_agrees::<f64>(&expr, &batch);
            assert_agrees::<f32>(&expr, &batch);
        });
    }

    /// The derivatives of one sample: the list of [Block::derivatives],
    /// and the item of each constant in its column of
    /// [Block::derivative_column].
    type Derivatives = (Vec<(usize, f64)>, Vec<f64>);

    /// Returns the derivatives of each sample from an evaluator for blocks.
    fn lists_and_columns(
        evaluator: &mut BlockEvaluator<'_, f64>,
        constants: &[f64],
    ) -> Vec<Derivatives> {
        let mut samples = Vec::new();
        evaluator.each_block(constants, Pass::Backward, |block| {
            let columns: Vec<Vec<f64>> = (0..constants.len())
                .map(|position| {
                    let mut column = Vec::new();
                    block.derivative_column(position, &mut column);
                    assert_eq!(column.len(), block.len());
                    column
                })
                .collect();
            samples.extend((0..block.len()).map(|row| {
                let mut list = Vec::new();
                block.derivatives(row, &mut list);
                (list, columns.iter().map(|column| column[row]).collect())
            }));
        });
        samples
    }

    /// Calls `check` with each expression of the tests, its program and
    /// its constants.
    fn for_each_expression(check: impl Fn(&str, &Program, &[f64])) {
        let mut random = Random(13);
        let random: Vec<String> = (0..200).map(|i| random.expr(1 + i % 3)).collect();
        EXPRESSIONS
            .iter()
            .copied()
            .chain(random.iter().map(String::as_str))
            .for_each(|expr| {
                let n: Node = expr.parse().unwrap();
                let program = Program::new(&n);
                let constants: Vec<f64> = program.constants(&n).unwrap();
                check(expr, &program, &constants);
            });
    }

    #[test]
    fn derivative_columns_agree_with_the_derivatives_of_each_sample() {
        let batch = batch();
        for_each_expression(|expr, program, constants| {
            let mut evaluator = BlockEvaluator::<f64>::new(program, &batch);
            lists_and_columns(&mut evaluator, constants)
                .iter()
                .enumerate()
                .for_each(|(row, (list, column))| {
                    // A constant that is not in the list has a derivative
                    // of zero.
                    let expected = list.iter().fold(
                        vec![0.0; constants.len()],
                        |mut expected, (position, derivative)| {
                            expected[*position] = *derivative;
                            expected
                        },
                    );
                    assert_eq!(column, &expected, "{expr}, sample {row}");
                });
        });
    }

    #[test]
    fn derivatives_for_some_constants_agree_with_the_derivatives_for_all_constants() {
        let batch = batch();
        for_each_expression(|expr, program, constants| {
            // Each second constant, and a position that the program does
            // not have.
            let chosen = |position: usize| position.is_multiple_of(2);
            let positions = (0..constants.len() + 1).filter(|position| chosen(*position));
            let all = lists_and_columns(&mut BlockEvaluator::new(program, &batch), constants);
            let some = lists_and_columns(
                &mut BlockEvaluator::new(program, &batch).with_derivatives_for(positions),
                constants,
            );
            all.iter()
                .zip(&some)
                .enumerate()
                .for_each(|(row, (all, some))| {
                    let list: Vec<(usize, f64)> =
                        all.0.iter().copied().filter(|d| chosen(d.0)).collect();
                    let column: Vec<f64> = all
                        .1
                        .iter()
                        .enumerate()
                        .map(|(position, d)| if chosen(position) { *d } else { 0.0 })
                        .collect();
                    assert_eq!(some, &(list, column), "{expr}, sample {row}");
                });
        });
    }

    #[test]
    fn derivative_column_is_zero_without_a_backward_pass() {
        let n: Node = "3 * x".parse().unwrap();
        let program = Program::new(&n);
        let batch = batch();
        let mut column = vec![1.0];
        BlockEvaluator::<f64>::new(&program, &batch).each_block(&[3.0], Pass::Forward, |block| {
            block.derivative_column(0, &mut column);
            assert_eq!(column, vec![0.0; block.len()]);
        });
    }

    /// Asserts that the two evaluators give the same value and the same
    /// derivative of the root for each node, if each node is requested.
    fn assert_nodes_agree(expr: &str, batch: &Batch) {
        let n: Node = expr.parse().unwrap_or_else(|e| panic!("{expr}: {e:?}"));
        let program = Program::new(&n);
        let constants: Vec<f64> = program.constants(&n).unwrap();
        let ids: Vec<NodeId> = program.index().ids().collect();
        let names: Vec<&str> = batch.names().collect();
        // For each sample, the value and the derivative of each node.
        type Row = Vec<(NodeValue<f64>, Option<f64>)>;
        let mut evaluator = program.evaluator::<f64>(batch);
        let expected: Vec<Row> = (0..batch.sample_count())
            .map(|row| {
                let backward = evaluator.forward(row, &constants).unwrap().backward();
                let values = backward.values().iter().copied();
                values
                    .zip(backward.sensitivities().iter().copied())
                    .collect()
            })
            .collect();
        BlockEvaluator::<f64>::with_sensitivities(&program, batch, &ids).each_block(
            &constants,
            Pass::Backward,
            |block| {
                ids.iter().for_each(|id| {
                    let column = block.sensitivities(*id);
                    // A node with a uniform parent has no column.
                    let in_uniform = program.index().parent(*id).is_some_and(|parent| {
                        let parent = program.index().node(&n, parent).unwrap();
                        !parent.variables().any(|v| names.contains(&v.ident()))
                    });
                    if in_uniform {
                        assert_eq!(column, None, "{expr}, {id:?}");
                        return;
                    }
                    (0..block.len()).for_each(|row| {
                        let sample = block.first_sample() + row;
                        let (value, sensitivity) = expected[sample][id.index()];
                        if let NodeValue::Real(value) = value {
                            assert_eq!(block.real(*id, row), Some(value), "{expr}, {id:?}");
                        }
                        if block.root(row).is_none() {
                            return;
                        }
                        let (x, y) = (
                            sensitivity.unwrap_or(0.0),
                            column.map_or(0.0, |column| column[row]),
                        );
                        assert!(
                            (x - y).abs() <= 8.0 * f64::EPSILON * x.abs(),
                            "{expr}, sample {sample}, {id:?}: derivative {x} and {y}"
                        );
                    });
                });
            },
        );
    }

    #[test]
    fn requested_sensitivities_agree_with_the_evaluation_of_each_sample() {
        let batch = batch();
        EXPRESSIONS
            .iter()
            .for_each(|expr| assert_nodes_agree(expr, &batch));
        let mut random = Random(13);
        (0..300).for_each(|i| assert_nodes_agree(&random.expr(1 + i % 3), &batch));
    }

    #[test]
    fn sensitivities_need_a_backward_pass() {
        let n: Node = "2 * x".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        let program = Program::new(&n);
        let x = program.index().id_at([1]).unwrap();
        let mut evaluator = BlockEvaluator::<f64>::with_sensitivities(&program, &batch, &[x]);
        evaluator.each_block(&[2.0], Pass::Forward, |block| {
            assert_eq!(block.sensitivities(x), None);
        });
        evaluator.each_block(&[2.0], Pass::Backward, |block| {
            assert_eq!(block.sensitivities(x), Some([2.0, 2.0].as_slice()));
        });
    }

    /// The results of one sample: the result of the root, the derivative
    /// of the root with respect to each constant that has an effect, and
    /// the derivative of the root with respect to one node.
    type Derived = (NodeValue<f64>, Vec<(usize, f64)>, Option<f64>);

    /// Returns the results of each sample. `node` is the node for the
    /// derivative of the root.
    fn results(
        evaluator: &mut BlockEvaluator<'_, f64>,
        constants: &[f64],
        node: NodeId,
    ) -> Vec<Derived> {
        let mut samples = Vec::new();
        evaluator
            .run(constants, Pass::Backward, |block| {
                samples.extend((0..block.len()).map(|row| {
                    let mut derivatives = Vec::new();
                    block.derivatives(row, &mut derivatives);
                    let sensitivity = block.sensitivities(node).map(|column| column[row]);
                    (block.result(row), derivatives, sensitivity)
                }));
            })
            .unwrap();
        samples
    }

    #[test]
    fn set_column_agrees_with_a_new_evaluator() {
        let n: Node = "{2 * x + y if x < 0.5; otherwise 3 * x * y} / g"
            .parse()
            .unwrap();
        let program = Program::new(&n);
        let constants: Vec<f64> = program.constants(&n).unwrap();
        let x = program.variable_ids("x").next().unwrap();
        let count = BLOCK_SIZE + 190;
        let mut random = Random(17);
        let mut column = |low: f64, high: f64| -> Vec<f64> {
            (0..count).map(|_| random.real(low, high)).collect()
        };
        let (first, second, y) = (column(-2.0, 2.0), column(-2.0, 2.0), column(0.5, 4.0));
        let g: Vec<f64> = column(-3.0, 3.0).into_iter().map(f64::round).collect();
        let batch = |x: &[f64]| {
            Batch::new([("x", x.to_vec()), ("y", y.clone()), ("g", g.clone())]).unwrap()
        };
        let expected = |values: &[f64]| {
            let mut evaluator = BlockEvaluator::with_sensitivities(&program, &batch(values), &[x]);
            results(&mut evaluator, &constants, x)
        };
        let mut evaluator = BlockEvaluator::with_sensitivities(&program, &batch(&first), &[x]);
        assert_eq!(results(&mut evaluator, &constants, x), expected(&first));
        evaluator.set_column("x", &second).unwrap();
        assert_eq!(results(&mut evaluator, &constants, x), expected(&second));
        evaluator.set_column("x", &first).unwrap();
        assert_eq!(results(&mut evaluator, &constants, x), expected(&first));
    }

    #[test]
    fn set_column_accepts_a_value_that_is_not_finite() {
        let n: Node = "2 * x + 1".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        let program = Program::new(&n);
        let x = program.variable_ids("x").next().unwrap();
        let mut evaluator = BlockEvaluator::<f64>::with_sensitivities(&program, &batch, &[x]);
        let overflow = NodeValue::Error {
            kind: ErrorKind::Overflow,
            origin: false,
        };
        evaluator.set_column("x", &[f64::INFINITY, 3.0]).unwrap();
        let found = results(&mut evaluator, &[2.0, 1.0], x);
        assert_eq!(found[0].0, overflow);
        assert_eq!(found[0].1, vec![]);
        assert_eq!(
            found[1],
            (NodeValue::Real(7.0), vec![(0, 3.0), (1, 1.0)], Some(2.0))
        );
        // The evaluator has no error after the column is finite again.
        evaluator.set_column("x", &[4.0, 3.0]).unwrap();
        let found = results(&mut evaluator, &[2.0, 1.0], x);
        assert_eq!(
            found[0],
            (NodeValue::Real(9.0), vec![(0, 4.0), (1, 1.0)], Some(2.0))
        );
    }

    #[test]
    fn set_column_rejects_a_column_that_it_cannot_replace() {
        let n: Node = "s[A: 1, B: 2] * x + missing".parse().unwrap();
        let ty = EnumTy::new(["A", "B"]).unwrap();
        let batch = Batch::new([("x", vec![1.0, 2.0]), ("other", vec![1.0, 2.0])])
            .unwrap()
            .with_categories("s", ty.clone(), (0..2).map(|i| ty.variant_at(i).unwrap()))
            .unwrap();
        let program = Program::new(&n);
        let mut evaluator = BlockEvaluator::<f64>::new(&program, &batch);
        let name = |name: &str| name.to_string();
        assert_eq!(
            evaluator.set_column("other", &[1.0, 2.0]),
            Err(ColumnError::UnknownVariable(name("other")))
        );
        assert_eq!(
            evaluator.set_column("s", &[1.0, 2.0]),
            Err(ColumnError::NoRealColumn(name("s")))
        );
        assert_eq!(
            evaluator.set_column("missing", &[1.0, 2.0]),
            Err(ColumnError::NoRealColumn(name("missing")))
        );
        assert_eq!(
            evaluator.set_column("x", &[1.0]),
            Err(ColumnError::LengthMismatch {
                name: name("x"),
                expected: 2,
                found: 1
            })
        );
    }

    #[test]
    fn run_rejects_a_wrong_number_of_constants() {
        let n: Node = "2 * x".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        let program = Program::new(&n);
        let mut blocks = 0;
        let result =
            BlockEvaluator::<f64>::new(&program, &batch).run(&[], Pass::Forward, |_| blocks += 1);
        assert_eq!(
            result,
            Err(ProgramError::ConstantCount {
                expected: 1,
                found: 0
            })
        );
        assert_eq!(blocks, 0);
    }

    #[test]
    fn sensitivities_of_an_unknown_node_are_none() {
        let small: Node = "2 * x".parse().unwrap();
        let large: Node = "2 * x + 3 * y + 1".parse().unwrap();
        let batch = Batch::new([("x", vec![1.0, 2.0])]).unwrap();
        let program = Program::new(&small);
        let unknown = Program::new(&large).index().ids().last().unwrap();
        let mut evaluator = BlockEvaluator::<f64>::with_sensitivities(&program, &batch, &[unknown]);
        evaluator
            .run(&[2.0], Pass::Backward, |block| {
                assert_eq!(block.sensitivities(unknown), None);
            })
            .unwrap();
    }

    #[test]
    fn batch_with_no_samples_has_no_blocks() {
        let n: Node = "2 * x".parse().unwrap();
        let batch = Batch::new([("x", Vec::new())]).unwrap();
        let program = Program::new(&n);
        let mut blocks = 0;
        BlockEvaluator::<f64>::new(&program, &batch)
            .each_block(&[2.0], Pass::Backward, |_| blocks += 1);
        assert_eq!(blocks, 0);
    }
}

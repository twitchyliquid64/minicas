//! The trace of an evaluation: the value of each node of an expression.
use crate::ast::{Binary, EvalContext, EvalError, Node, Unary};
use crate::{Path, TyValue};
use std::hash::{DefaultHasher, Hash, Hasher};

/// The identifier of a node in one expression. The identifier is the index
/// of the node in pre-order, the same order as [Node::iter]. The root has
/// the index 0.
///
/// An identifier is valid for one expression only. Get identifiers from a
/// [NodeIndex] or a [Trace].
///
/// ```
/// # use minicas_core::ast::{Node, NodeIndex};
/// let n: Node = "x + 2y".parse().unwrap();
/// let index = NodeIndex::new(&n);
/// assert_eq!(index.root().index(), 0);
/// assert_eq!(index.id_at([1, 1]).unwrap().index(), 4);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub(crate) u32);

impl NodeId {
    /// Returns the identifier of the node at the pre-order index.
    fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("an expression has fewer than 2^32 nodes"))
    }

    /// Returns the pre-order index of the node.
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The result of one node in a [Trace].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Observation {
    /// The node has this value.
    Value(TyValue),
    /// The node has no value. The error can come from the node or from one
    /// of its subexpressions.
    Error(EvalError),
    /// The evaluation did not use the node. The node is in a part of a
    /// piecewise function that the evaluation did not select.
    NotReached,
}

impl Observation {
    /// Returns the value of the node, or `None` if the node has no value.
    pub fn value(&self) -> Option<&TyValue> {
        match self {
            Self::Value(v) => Some(v),
            Self::Error(_) | Self::NotReached => None,
        }
    }
}

impl From<Result<TyValue, EvalError>> for Observation {
    fn from(result: Result<TyValue, EvalError>) -> Self {
        match result {
            Ok(v) => Self::Value(v),
            Err(e) => Self::Error(e),
        }
    }
}

/// The result of each node of an expression for one evaluation. See
/// [Node::trace].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Trace {
    /// One observation for each node, in pre-order.
    observations: Vec<Observation>,
}

impl Trace {
    /// Returns the result of the root. It agrees with [Node::finite_eval].
    pub fn root(&self) -> &Observation {
        self.observations
            .first()
            .expect("an expression has at least one node")
    }

    /// Returns the result of the node, or `None` if the expression has no
    /// node with the identifier.
    pub fn get(&self, id: NodeId) -> Option<&Observation> {
        self.observations.get(id.index())
    }

    /// Returns an iterator over the identifier and the result of each node,
    /// in pre-order.
    pub fn iter(&self) -> impl Iterator<Item = (NodeId, &Observation)> {
        self.observations
            .iter()
            .enumerate()
            .map(|(i, observation)| (NodeId::from_index(i), observation))
    }

    /// Returns the number of nodes in the expression.
    pub fn node_count(&self) -> usize {
        self.observations.len()
    }
}

/// Appends a [Observation::NotReached] for the node and for each of its
/// subexpressions.
fn skip(n: &Node, out: &mut Vec<Observation>) {
    out.extend(n.iter().map(|_| Observation::NotReached));
}

/// Evaluates the node and appends the observations of the node and of its
/// subexpressions to `out`, in pre-order. Returns the result of the node.
fn trace_into<C: EvalContext + ?Sized>(
    n: &Node,
    ctx: &C,
    out: &mut Vec<Observation>,
) -> Result<TyValue, EvalError> {
    // The node comes before its subexpressions in pre-order, but its result
    // is known only after them. Reserve the position.
    let slot = out.len();
    out.push(Observation::NotReached);
    let result = match n {
        Node::Const(c) => Ok(c.value().clone()),
        Node::Var(v) => ctx
            .resolve_var(v.ident())
            .cloned()
            .ok_or_else(|| EvalError::UnknownIdent(v.ident().to_string())),
        Node::Unary(u) => trace_into(u.operand(), ctx, out).and_then(|v| Unary::eval_op(u.op(), v)),
        Node::Binary(b) => {
            // Evaluate the two operands, also if the left operand has an
            // error. The error of the left operand has priority, as in
            // `finite_eval`.
            let lhs = trace_into(b.lhs(), ctx, out);
            let rhs = trace_into(b.rhs(), ctx, out);
            lhs.and_then(|l| rhs.and_then(|r| Binary::eval_op(&b.op(), l, r)))
        }
        Node::Piecewise(p) => {
            // `None` until a condition selects a branch or has an error.
            let mut selected: Option<Result<TyValue, EvalError>> = None;
            for (body, condition) in p.iter_branches() {
                if selected.is_some() {
                    skip(body, out);
                    skip(condition, out);
                    continue;
                }
                // The body comes before the condition in pre-order, but the
                // condition decides if the body is evaluated.
                let mut condition_observations = Vec::new();
                match trace_into(condition, ctx, &mut condition_observations) {
                    Ok(TyValue::Bool(true)) => selected = Some(trace_into(body, ctx, out)),
                    Ok(TyValue::Bool(false)) => skip(body, out),
                    Ok(v) => {
                        skip(body, out);
                        selected = Some(Err(EvalError::UnexpectedType(vec![v.ty()])));
                    }
                    Err(e) => {
                        skip(body, out);
                        selected = Some(Err(e));
                    }
                }
                out.append(&mut condition_observations);
            }
            match selected {
                Some(result) => {
                    skip(p.else_branch(), out);
                    result
                }
                None => trace_into(p.else_branch(), ctx, out),
            }
        }
        Node::Embed(e) => match e.selected_position(ctx) {
            Ok(position) => {
                let (before, rest) = e.entries.split_at(position);
                let (selected, after) = rest
                    .split_first()
                    .expect("the position is the index of an entry");
                before.iter().for_each(|entry| skip(entry, out));
                let result = trace_into(selected, ctx, out);
                after.iter().for_each(|entry| skip(entry, out));
                result
            }
            Err(e_selector) => {
                e.entries.iter().for_each(|entry| skip(entry, out));
                Err(e_selector)
            }
        },
    };
    out[slot] = result.clone().into();
    result
}

impl Node {
    /// Evaluates the expression and returns the result of each node. The
    /// context gives the values of the variables.
    ///
    /// The result of the root agrees with [Node::finite_eval]. An operation
    /// evaluates all of its operands, so each operand has a value or an
    /// error. A piecewise function evaluates its conditions in order up to
    /// the first condition that is true or has an error, and then only the
    /// selected branch. Its other subexpressions are
    /// [Observation::NotReached]. An embedding evaluates only the entry
    /// that its selector selects.
    ///
    /// ```
    /// # use minicas_core::ast::{Node, NodeIndex, Observation};
    /// let n: Node = "{x / 0 if x < 0; otherwise 2x}".parse().unwrap();
    /// let trace = n.trace(&[("x", 3.into())]);
    /// assert_eq!(trace.root(), &Observation::Value(6.into()));
    ///
    /// let index = NodeIndex::new(&n);
    /// // The first branch is `x / 0`. The condition is false.
    /// assert_eq!(trace.get(index.id_at([0]).unwrap()), Some(&Observation::NotReached));
    /// assert_eq!(trace.get(index.id_at([1]).unwrap()), Some(&Observation::Value(false.into())));
    /// ```
    pub fn trace<C: EvalContext + ?Sized>(&self, ctx: &C) -> Trace {
        let mut observations = Vec::new();
        // The result of the root is also the first observation.
        let _root = trace_into(self, ctx, &mut observations);
        Trace { observations }
    }
}

/// The position of one node in a [NodeIndex].
#[derive(Debug, Clone, PartialEq, Eq)]
struct Entry {
    path: Path,
    parent: Option<NodeId>,
    children: Vec<NodeId>,
}

/// The structure of one expression: the path, the parent and the direct
/// subexpressions of each node, by [NodeId].
///
/// An index is valid for the expression that it was built from. A change to
/// the expression makes the index stale. [NodeIndex::describes] detects
/// this.
///
/// ```
/// # use minicas_core::ast::{Node, NodeIndex};
/// let mut n: Node = "x + 2y".parse().unwrap();
/// let index = NodeIndex::new(&n);
/// assert_eq!(index.node_count(), 5);
///
/// let y = index.id_at([1, 1]).unwrap();
/// assert_eq!(index.node(&n, y), Some(&Node::var("y")));
/// assert_eq!(index.parent(y), index.id_at([1]));
/// assert_eq!(index.children(index.root()).len(), 2);
///
/// assert!(index.describes(&n));
/// n = n + 1;
/// assert!(!index.describes(&n));
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NodeIndex {
    /// One entry for each node, in pre-order.
    entries: Vec<Entry>,
    /// The hash of the expression.
    hash: u64,
}

/// Returns the hash of the expression. The hash is stable only in one
/// process.
fn hash_of(n: &Node) -> u64 {
    let mut hasher = DefaultHasher::new();
    n.hash(&mut hasher);
    hasher.finish()
}

/// Appends the entries of the node and of its subexpressions, in pre-order.
/// Returns the identifier of the node.
fn index_into(n: &Node, path: Path, parent: Option<NodeId>, entries: &mut Vec<Entry>) -> NodeId {
    let id = NodeId::from_index(entries.len());
    entries.push(Entry {
        path: path.clone(),
        parent,
        children: Vec::new(),
    });
    let children = n
        .children()
        .enumerate()
        .map(|(step, child)| {
            let mut child_path = path.clone();
            child_path.push(step);
            index_into(child, child_path, Some(id), entries)
        })
        .collect();
    entries[id.index()].children = children;
    id
}

impl NodeIndex {
    /// Returns the index of the expression.
    pub fn new(n: &Node) -> Self {
        let mut entries = Vec::new();
        index_into(n, Path::default(), None, &mut entries);
        Self {
            entries,
            hash: hash_of(n),
        }
    }

    /// Returns the number of nodes in the expression.
    pub fn node_count(&self) -> usize {
        self.entries.len()
    }

    /// Returns the identifier of the root.
    pub fn root(&self) -> NodeId {
        NodeId(0)
    }

    /// Returns an iterator over the identifier of each node, in pre-order.
    /// A node comes before its subexpressions.
    pub fn ids(&self) -> impl DoubleEndedIterator<Item = NodeId> + use<> {
        (0..self.entries.len()).map(NodeId::from_index)
    }

    /// Returns the path from the root to the node, or `None` if the
    /// expression has no node with the identifier.
    pub fn path(&self, id: NodeId) -> Option<&Path> {
        self.entries.get(id.index()).map(|entry| &entry.path)
    }

    /// Returns the identifier of the node at the path, or `None` if the
    /// path does not exist. See [Node::get] for the meaning of the path.
    pub fn id_at(&self, path: impl IntoIterator<Item = usize>) -> Option<NodeId> {
        path.into_iter()
            .try_fold(self.root(), |id, step| self.children(id).get(step).copied())
    }

    /// Returns the identifier of the node that contains the node as a
    /// direct subexpression. Returns `None` for the root and for an
    /// identifier that the expression does not have.
    pub fn parent(&self, id: NodeId) -> Option<NodeId> {
        self.entries.get(id.index()).and_then(|entry| entry.parent)
    }

    /// Returns the identifiers of the direct subexpressions of the node, in
    /// the order of [Node::children]. The slice is empty for an identifier
    /// that the expression does not have.
    pub fn children(&self, id: NodeId) -> &[NodeId] {
        self.entries
            .get(id.index())
            .map_or(&[], |entry| entry.children.as_slice())
    }

    /// Returns the node with the identifier in the expression, or `None` if
    /// the expression has no such node. `root` must be the expression that
    /// the index describes.
    pub fn node<'a>(&self, root: &'a Node, id: NodeId) -> Option<&'a Node> {
        root.get(self.path(id)?.iter())
    }

    /// Returns true if the index was built from an expression equal to `n`.
    /// The check compares hashes, so a false positive is possible but not
    /// probable.
    pub fn describes(&self, n: &Node) -> bool {
        self.hash == hash_of(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(s: &str) -> Node {
        s.parse().unwrap()
    }

    #[test]
    fn root_agrees_with_finite_eval() {
        let ctx = [("x", TyValue::from(3)), ("y", (-2).into())];
        [
            "x + 2y",
            "x / (y + 2)",
            "pow(x, y) - |y|",
            "min(x, y) * max(x, y)",
            "{x if x > y; otherwise y}",
            "{x if y > x; x / 0 if x > 2; otherwise y}",
            "x ± 1",
            "z + 1",
            "sqrt(y)",
        ]
        .into_iter()
        .for_each(|s| {
            let n = parse(s);
            let expected: Observation = n.finite_eval(&ctx).into();
            assert_eq!(n.trace(&ctx).root(), &expected, "{s}");
        });
    }

    #[test]
    fn each_node_has_the_value_of_its_subexpression() {
        let ctx = [("x", TyValue::from(3)), ("y", 5.into())];
        let n = parse("(x + 1) * (y - x) / 2");
        let trace = n.trace(&ctx);
        assert_eq!(trace.node_count(), n.iter().count());
        n.iter()
            .zip(trace.iter())
            .for_each(|(sub, (_, observation))| {
                assert_eq!(observation, &Observation::from(sub.finite_eval(&ctx)));
            });
    }

    #[test]
    fn right_operand_is_evaluated_after_an_error_in_the_left_operand() {
        let n = parse("(1 / 0) + x");
        let trace = n.trace(&[("x", 2.into())]);
        let index = NodeIndex::new(&n);
        assert_eq!(trace.root(), &Observation::Error(EvalError::DivByZero));
        assert_eq!(
            trace.get(index.id_at([1]).unwrap()),
            Some(&Observation::Value(2.into()))
        );
    }

    #[test]
    fn piecewise_marks_unused_parts_as_not_reached() {
        let n = parse("{1 if x < 0; 2 if x < 10; 3 if x < 20; otherwise 4}");
        let index = NodeIndex::new(&n);
        let trace = n.trace(&[("x", 5.into())]);
        let at = |path: [usize; 1]| trace.get(index.id_at(path).unwrap()).unwrap().clone();
        assert_eq!(trace.root(), &Observation::Value(2.into()));
        // First branch: the condition is false, so the body is not used.
        assert_eq!(at([0]), Observation::NotReached);
        assert_eq!(at([1]), Observation::Value(false.into()));
        // Second branch: selected.
        assert_eq!(at([2]), Observation::Value(2.into()));
        assert_eq!(at([3]), Observation::Value(true.into()));
        // Third branch and the otherwise value: not used.
        assert_eq!(at([4]), Observation::NotReached);
        assert_eq!(at([5]), Observation::NotReached);
        assert_eq!(at([6]), Observation::NotReached);
        assert_eq!(trace.node_count(), n.iter().count());
    }

    #[test]
    fn piecewise_uses_the_otherwise_value_when_no_condition_is_true() {
        let n = parse("{1 if x < 0; otherwise x + 1}");
        let index = NodeIndex::new(&n);
        let trace = n.trace(&[("x", 5.into())]);
        assert_eq!(trace.root(), &Observation::Value(6.into()));
        assert_eq!(
            trace.get(index.id_at([2]).unwrap()),
            Some(&Observation::Value(6.into()))
        );
    }

    #[test]
    fn piecewise_stops_at_a_condition_with_an_error() {
        let n = parse("{1 if z < 0; otherwise 2}");
        let trace = n.trace(&());
        let index = NodeIndex::new(&n);
        assert_eq!(
            trace.root(),
            &Observation::Error(EvalError::UnknownIdent("z".to_string()))
        );
        assert_eq!(
            trace.get(index.id_at([0]).unwrap()),
            Some(&Observation::NotReached)
        );
        assert_eq!(
            trace.get(index.id_at([2]).unwrap()),
            Some(&Observation::NotReached)
        );
        assert_eq!(trace.node_count(), n.iter().count());
    }

    #[test]
    fn plus_or_minus_is_an_error_at_its_node_only() {
        let n = parse("x ± 1");
        let trace = n.trace(&[("x", 2.into())]);
        let index = NodeIndex::new(&n);
        assert_eq!(trace.root(), &Observation::Error(EvalError::Multiple));
        assert_eq!(
            trace.get(index.id_at([0]).unwrap()),
            Some(&Observation::Value(2.into()))
        );
    }

    #[test]
    fn index_ids_follow_pre_order() {
        let n = parse("{x + 1 if x < 0; otherwise |x| * 2}");
        let index = NodeIndex::new(&n);
        assert_eq!(index.node_count(), n.iter().count());
        index.ids().zip(n.iter()).for_each(|(id, sub)| {
            assert_eq!(index.node(&n, id), Some(sub));
        });
    }

    #[test]
    fn index_parent_and_children_agree() {
        let n = parse("(x + 1) * (y - 2)");
        let index = NodeIndex::new(&n);
        assert_eq!(index.parent(index.root()), None);
        index.ids().for_each(|id| {
            index
                .children(id)
                .iter()
                .for_each(|child| assert_eq!(index.parent(*child), Some(id)));
        });
    }

    #[test]
    fn index_rejects_unknown_ids_and_paths() {
        let n = parse("x + 1");
        let index = NodeIndex::new(&n);
        assert_eq!(index.id_at([2]), None);
        assert_eq!(index.id_at([0, 0]), None);
        let other = NodeIndex::new(&parse("x + 1 + 2 + 3"));
        let unknown = other.ids().last().unwrap();
        assert_eq!(index.path(unknown), None);
        assert_eq!(index.parent(unknown), None);
        assert!(index.children(unknown).is_empty());
        assert_eq!(index.node(&n, unknown), None);
    }

    #[test]
    fn index_hashes_a_constant_with_a_long_continued_fraction() {
        // The value 3^2000 / 4^2000 has a continued fraction with thousands
        // of terms. The hash of the constant must not recurse over them.
        let mut n = parse("pow(3/4, 2000) * x");
        crate::ast::fold(&mut n).unwrap();
        let index = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || NodeIndex::new(&n).node_count())
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(index, 3);
    }

    #[test]
    fn equal_rationals_have_equal_hashes() {
        let rational = |numer: i64, denom: i64| {
            TyValue::Rational(num::BigRational::new(numer.into(), denom.into()))
        };
        assert_eq!(rational(1, 2), rational(2, 4));
        assert_eq!(
            hash_of(&Node::from(rational(1, 2))),
            hash_of(&Node::from(rational(-3, -6)))
        );
    }
}

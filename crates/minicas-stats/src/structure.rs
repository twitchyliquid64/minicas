//! A key and a similarity for the structure of an expression. The values
//! of the constants that a fit changes are not part of the structure.

use minicas_core::TyValue;
use minicas_core::ast::{BinaryOp, Node, UnaryOp};
use std::hash::{Hash, Hasher};

/// A hash function with the same result for each run: FNV-1a with 64
/// bits, and one more step that mixes the bits.
struct Fnv(u64);

impl Fnv {
    fn new() -> Self {
        // The offset basis of FNV-1a for 64 bits.
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for Fnv {
    fn write(&mut self, bytes: &[u8]) {
        self.0 = bytes.iter().fold(self.0, |hash, byte| {
            // The prime of FNV-1a for 64 bits.
            (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
        });
    }

    fn finish(&self) -> u64 {
        // The last step of the SplitMix64 generator. FNV-1a changes the
        // high bits too little for input that is a few machine words.
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }
}

/// Returns the hash of the value.
fn hash_of(value: impl Hash) -> u64 {
    let mut hasher = Fnv::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// The kind of a node, for the hash. Two nodes with different kinds have
/// different hashes.
#[derive(Hash)]
enum Kind {
    /// A rational constant that is not part of the structure.
    Coefficient,
    Constant,
    Variable,
    Unary,
    Binary,
    Piecewise,
    Embed,
}

/// The use of the rational constants of a subexpression.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    /// A fit changes the constant, so its value is not part of the
    /// structure.
    Coefficient,
    /// The value of the constant is part of the structure.
    Exact,
}

/// One subexpression of a [StructureSignature].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Subtree {
    hash: u64,
    /// The number of nodes of the subexpression.
    size: u64,
}

/// Returns true if the result of the operation does not change when its
/// operands are grouped or ordered differently.
fn is_associative_and_commutative(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add | BinaryOp::Mul | BinaryOp::Min | BinaryOp::Max
    )
}

/// Appends to `out` the operands of a chain of the operation: the
/// operands of `node` if `node` is that operation, and `node` if not.
/// Returns the number of nodes of the chain that are the operation.
fn chain<'a>(op: BinaryOp, node: &'a Node, out: &mut Vec<&'a Node>) -> u64 {
    match node {
        Node::Binary(binary) if binary.op == op => {
            1 + chain(op, &binary.lhs, out) + chain(op, &binary.rhs, out)
        }
        _ => {
            out.push(node);
            0
        }
    }
}

/// Appends the subexpressions of `node` to `out`, and returns the item of
/// `node`.
fn visit(node: &Node, role: Role, out: &mut Vec<Subtree>) -> Subtree {
    let operands = |nodes: &[&Node], role: Role, out: &mut Vec<Subtree>| -> Vec<Subtree> {
        nodes.iter().map(|node| visit(node, role, out)).collect()
    };
    let hashes = |operands: &[Subtree]| operands.iter().map(|s| s.hash).collect::<Vec<_>>();
    let sizes = |operands: &[Subtree]| operands.iter().map(|s| s.size).sum::<u64>();
    let subtree = match node {
        Node::Const(constant) => Subtree {
            hash: match (constant.value(), role) {
                (TyValue::Rational(_), Role::Coefficient) => hash_of(Kind::Coefficient),
                (value, _) => hash_of((Kind::Constant, value)),
            },
            size: 1,
        },
        Node::Var(variable) => Subtree {
            hash: hash_of((Kind::Variable, variable.ident())),
            size: 1,
        },
        // The parser gives the negation of a constant for a negative
        // number. It is one coefficient, as the constant with that value
        // is.
        Node::Unary(unary)
            if unary.op == UnaryOp::Negate
                && role == Role::Coefficient
                && matches!(
                    unary.val.as_const().map(|c| c.value()),
                    Some(TyValue::Rational(_))
                ) =>
        {
            Subtree {
                hash: hash_of(Kind::Coefficient),
                size: 1,
            }
        }
        Node::Unary(unary) => {
            let operand = visit(&unary.val, role, out);
            Subtree {
                hash: hash_of((Kind::Unary, unary.op, operand.hash)),
                size: 1 + operand.size,
            }
        }
        Node::Binary(binary) if is_associative_and_commutative(binary.op) => {
            let mut nodes = Vec::new();
            let operations = chain(binary.op, node, &mut nodes);
            let operands = operands(&nodes, role, out);
            let mut hashes = hashes(&operands);
            hashes.sort_unstable();
            Subtree {
                hash: hash_of((Kind::Binary, binary.op, hashes)),
                size: operations + sizes(&operands),
            }
        }
        Node::Binary(binary) => {
            // The exponent of a power, the index of a root and each
            // constant in a comparison keep their values.
            let (left, right) = match binary.op {
                BinaryOp::Pow | BinaryOp::Root => (role, Role::Exact),
                BinaryOp::Cmp(_) => (Role::Exact, Role::Exact),
                _ => (role, role),
            };
            let (lhs, rhs) = (
                visit(&binary.lhs, left, out),
                visit(&binary.rhs, right, out),
            );
            Subtree {
                hash: hash_of((Kind::Binary, binary.op, lhs.hash, rhs.hash)),
                size: 1 + lhs.size + rhs.size,
            }
        }
        Node::Piecewise(piecewise) => {
            let nodes: Vec<&Node> = piecewise
                .iter_branches()
                .flat_map(|(a, b)| [a, b])
                .chain([piecewise.else_branch()])
                .collect();
            let operands = operands(&nodes, role, out);
            Subtree {
                hash: hash_of((Kind::Piecewise, hashes(&operands))),
                size: 1 + sizes(&operands),
            }
        }
        Node::Embed(embed) => {
            let nodes: Vec<&Node> = embed.entries().map(|(_, entry)| entry).collect();
            let operands = operands(&nodes, role, out);
            Subtree {
                hash: hash_of((
                    Kind::Embed,
                    embed.selector().ident(),
                    embed.ty(),
                    hashes(&operands),
                )),
                size: 1 + sizes(&operands),
            }
        }
    };
    out.push(subtree);
    subtree
}

/// A hash of the structure of an expression. Two expressions with the
/// same structure have the same key.
///
/// The structure of an expression is the expression without the values of
/// the constants that a fit changes (see
/// [fittable_constants](crate::fittable_constants)):
///
/// - Each rational constant has the same hash, with these exceptions: the
///   exponent of a power, the index of a root and each constant in a
///   comparison keep their values.
/// - The order and the grouping of the operands of a sum, a product, a
///   minimum or a maximum have no effect.
/// - The name of a variable is part of the structure. Its type is not.
///
/// The key does not use algebra: `2 * (3 * x)` and `6 * x` have different
/// keys. Fold and simplify an expression before you get its key. The one
/// exception is the negation of a constant, which is a coefficient.
///
/// Two expressions with different structures have the same key with a
/// probability of about 1 in 2^64. The key is the same for each run of one
/// version of the crate. A different version can give a different key, so
/// do not store a key.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::StructureKey;
/// let key = |text: &str| StructureKey::of(&text.parse::<Node>().unwrap());
/// assert_eq!(key("2 * x + 1"), key("0.5 + x * 7"));
/// assert_ne!(key("2 * x + 1"), key("2 * y + 1"));
/// assert_ne!(key("pow(x, 2)"), key("pow(x, 3)"));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StructureKey(u64);

impl StructureKey {
    /// Returns the key of the expression.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::StructureKey;
    /// let a: Node = "{2 * x if x < 3; otherwise 1}".parse().unwrap();
    /// let b: Node = "{5 * x if x < 3; otherwise 0}".parse().unwrap();
    /// let c: Node = "{2 * x if x < 4; otherwise 1}".parse().unwrap();
    /// assert_eq!(StructureKey::of(&a), StructureKey::of(&b));
    /// // The constant of a comparison is part of the structure.
    /// assert_ne!(StructureKey::of(&a), StructureKey::of(&c));
    /// ```
    pub fn of(expr: &Node) -> Self {
        Self(visit(expr, Role::Coefficient, &mut Vec::new()).hash)
    }

    /// Returns the key as a number.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::StructureKey;
    /// let n: Node = "x".parse().unwrap();
    /// assert_eq!(StructureKey::of(&n).value(), StructureKey::of(&n).value());
    /// ```
    pub fn value(self) -> u64 {
        self.0
    }
}

/// The structures of the subexpressions of an expression. It gives a
/// similarity of two expressions that the values of the coefficients do
/// not change.
///
/// The signature holds the [StructureKey] and the number of nodes of each
/// subexpression. A chain of one operation that is associative and
/// commutative, such as `a + b + c`, is one subexpression with three
/// operands.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::StructureSignature;
/// let signature = |text: &str| StructureSignature::of(&text.parse::<Node>().unwrap());
/// let a = signature("2 * x + 3 * pow(y, 2)");
/// // Different coefficients and a different order.
/// assert_eq!(a.similarity(&signature("pow(y, 2) * 0.1 + 7 * x")), 1.0);
/// // One term is different.
/// let near = a.similarity(&signature("2 * x + 3 * pow(z, 2)"));
/// // No subexpression is the same, but for a coefficient.
/// let far = a.similarity(&signature("|z| / (1 + z)"));
/// assert!(0.0 < far && far < near && near < 1.0);
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StructureSignature {
    key: StructureKey,
    /// The subexpressions, in ascending order.
    subtrees: Vec<Subtree>,
}

impl StructureSignature {
    /// Returns the signature of the expression.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::{StructureKey, StructureSignature};
    /// let n: Node = "2 * x + 1".parse().unwrap();
    /// assert_eq!(StructureSignature::of(&n).key(), StructureKey::of(&n));
    /// ```
    pub fn of(expr: &Node) -> Self {
        let mut subtrees = Vec::new();
        let root = visit(expr, Role::Coefficient, &mut subtrees);
        subtrees.sort_unstable();
        Self {
            key: StructureKey(root.hash),
            subtrees,
        }
    }

    /// Returns the key of the expression.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::StructureSignature;
    /// let signature = |text: &str| StructureSignature::of(&text.parse::<Node>().unwrap());
    /// assert_eq!(signature("2 * x").key(), signature("x * 3").key());
    /// ```
    pub fn key(&self) -> StructureKey {
        self.key
    }

    /// Returns the similarity of the two expressions, in the range from 0
    /// to 1. Two expressions with the same structure have the similarity
    /// one. Two expressions have the similarity zero if no subexpression
    /// of one has the structure of a subexpression of the other.
    ///
    /// The similarity is the weighted Jaccard index of the two collections
    /// of subexpressions. The weight of a subexpression is its number of
    /// nodes, so a large subexpression that the two expressions share has
    /// a larger effect than a variable that they share. A subexpression
    /// that occurs two times counts two times.
    ///
    /// One minus the similarity is a distance: it is symmetric, and it
    /// obeys the triangle inequality.
    ///
    /// ```
    /// # use minicas_core::ast::Node;
    /// # use minicas_stats::StructureSignature;
    /// let signature = |text: &str| StructureSignature::of(&text.parse::<Node>().unwrap());
    /// let (a, b) = (signature("x + y"), signature("x * y"));
    /// // The variables are the same, and the roots are different: the
    /// // shared weight is 2 and the weight of the union is 2 + 3 + 3.
    /// assert_eq!(a.similarity(&b), 0.25);
    /// assert_eq!(a.similarity(&b), b.similarity(&a));
    /// ```
    pub fn similarity(&self, other: &Self) -> f64 {
        // The two lists are in the same order, so one pass finds the
        // subexpressions that the two lists share. An item of one list
        // pairs with at most one item of the other list.
        let (mut a, mut b) = (
            self.subtrees.iter().peekable(),
            other.subtrees.iter().peekable(),
        );
        let mut shared = 0u64;
        while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
            match x.cmp(y) {
                std::cmp::Ordering::Less => drop(a.next()),
                std::cmp::Ordering::Greater => drop(b.next()),
                std::cmp::Ordering::Equal => {
                    shared += x.size;
                    a.next();
                    b.next();
                }
            }
        }
        let total = |s: &Self| s.subtrees.iter().map(|subtree| subtree.size).sum::<u64>();
        // The weight of the union is the two totals minus the weight that
        // the totals count two times.
        shared as f64 / (total(self) + total(other) - shared) as f64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(text: &str) -> StructureKey {
        StructureKey::of(&text.parse::<Node>().unwrap())
    }

    fn similarity(a: &str, b: &str) -> f64 {
        let signature = |text: &str| StructureSignature::of(&text.parse::<Node>().unwrap());
        signature(a).similarity(&signature(b))
    }

    #[test]
    fn coefficients_do_not_change_the_key() {
        assert_eq!(key("2 * x + 1"), key("-0.25 * x + 1000"));
        assert_eq!(key("s[A: 1, B: 2] * x"), key("s[A: 5, B: -3] * x"));
        assert_eq!(key("min(x, 3)"), key("min(x, 4)"));
    }

    #[test]
    fn structural_constants_change_the_key() {
        assert_ne!(key("pow(x, 2)"), key("pow(x, 3)"));
        assert_ne!(key("root(x, 2)"), key("root(x, 3)"));
        assert_ne!(
            key("{x if x < 1; otherwise 0}"),
            key("{x if x < 2; otherwise 0}")
        );
        assert_ne!(
            key("{x if x + 1 < y; otherwise 0}"),
            key("{x if x + 2 < y; otherwise 0}")
        );
        // The base of a power is a coefficient.
        assert_eq!(key("pow(2, x)"), key("pow(3, x)"));
    }

    #[test]
    fn order_and_grouping_of_some_operations_do_not_change_the_key() {
        assert_eq!(key("x + y"), key("y + x"));
        assert_eq!(key("(x + y) + z"), key("y + (z + x)"));
        assert_eq!(key("x * (y * 2)"), key("(2 * x) * y"));
        assert_eq!(key("max(x, y)"), key("max(y, x)"));
        assert_ne!(key("x - y"), key("y - x"));
        assert_ne!(key("x / y"), key("y / x"));
        assert_ne!(key("pow(x, y)"), key("pow(y, x)"));
    }

    #[test]
    fn different_structures_have_different_keys() {
        let texts = [
            "x",
            "y",
            "1",
            "x + y",
            "x * y",
            "x - y",
            "x / y",
            "|x|",
            "-x",
            "min(x, y)",
            "max(x, y)",
            "x + 1",
            "x * 2",
            "x + y + z",
            "x + y * z",
            "(x + y) * z",
            "{x if x < 1; otherwise y}",
            "{y if x < 1; otherwise x}",
            "s[A: 1, B: 2]",
            "t[A: 1, B: 2]",
            "s[A: x, B: 2]",
            "s[A: 1, B: x]",
            "x == 1",
            "x < 1",
            "x <= 1",
        ];
        let keys: Vec<StructureKey> = texts.iter().map(|text| key(text)).collect();
        keys.iter().enumerate().for_each(|(i, a)| {
            keys.iter()
                .enumerate()
                .filter(|(j, _)| i != *j)
                .for_each(|(j, b)| {
                    assert_ne!(a, b, "{} and {}", texts[i], texts[j]);
                });
        });
    }

    #[test]
    fn similarity_is_one_for_the_same_structure() {
        assert_eq!(similarity("2 * x + pow(y, 2)", "pow(y, 2) + x * 9"), 1.0);
    }

    #[test]
    fn similarity_is_zero_with_no_shared_subexpression() {
        assert_eq!(similarity("x + y", "|z| / w"), 0.0);
    }

    #[test]
    fn similarity_is_larger_for_a_smaller_change() {
        let base = "2 * x * y + 3 * pow(z, 2) + 1";
        let coefficient = similarity(base, "5 * x * y + 4 * pow(z, 2) + 0");
        let exponent = similarity(base, "2 * x * y + 3 * pow(z, 3) + 1");
        let term = similarity(base, "2 * x * y + 3 * |w| + 1");
        let other = similarity(base, "{w if w < 0; otherwise 1 / w}");
        assert_eq!(coefficient, 1.0);
        assert!(
            exponent < 1.0 && term < exponent && other < term,
            "{exponent} {term} {other}"
        );
    }

    #[test]
    fn a_repeated_subexpression_counts_for_each_occurrence() {
        // `x * x` has two items for `x`, and `x` has one. The shared
        // weight is 1 and the weight of the union is (1 + 1 + 3) + 1 - 1.
        assert_eq!(similarity("x * x", "x"), 0.2);
    }

    #[test]
    fn a_chain_is_one_subexpression() {
        // The two expressions share `x`, `y` and `z`. No sum of two
        // variables is a subexpression of the chain.
        assert_eq!(similarity("x + y + z", "(z + y) + x"), 1.0);
        assert_eq!(similarity("x + y + z", "x + y"), 2.0 / (8.0 + 5.0 - 2.0));
    }
}

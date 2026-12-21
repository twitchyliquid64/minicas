//! Implements constant folding of an expression.
use crate::ast::{Binary, EvalError, Node, Order, Unary};

/// An error from [fold]. It holds the error of each constant subexpression
/// that has no value, such as `1/0`, in post-order.
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
#[error("{count} constant subexpressions have no value", count = self.errors().count())]
pub struct FoldError {
    #[source]
    first: EvalError,
    rest: Vec<EvalError>,
}

impl FoldError {
    /// Returns the error of the first constant subexpression that has no
    /// value.
    pub fn first(&self) -> &EvalError {
        &self.first
    }

    /// Returns the error of each constant subexpression that has no value,
    /// in post-order.
    pub fn errors(&self) -> impl Iterator<Item = &EvalError> {
        std::iter::once(&self.first).chain(&self.rest)
    }
}

/// Replaces each constant subexpression with its value.
///
/// # Errors
///
/// Returns a [FoldError] if some constant subexpressions have no value,
/// such as `1/0`. Those subexpressions stay unchanged, and `fold` still folds
/// the other subexpressions.
///
/// ```
/// # use minicas_core::ast::{EvalError, Node, fold};
/// let mut n: Node = "x + 2 * 3".parse().unwrap();
/// assert_eq!(fold(&mut n), Ok(()));
/// assert_eq!(n, "x + 6".parse().unwrap());
///
/// let mut n: Node = "1 / 0 + 2 * 3 + 2 / 0".parse().unwrap();
/// let error = fold(&mut n).unwrap_err();
/// assert_eq!(error.errors().count(), 2);
/// assert_eq!(error.first(), &EvalError::DivByZero);
/// assert_eq!(n, "1 / 0 + 6 + 2 / 0".parse().unwrap());
///
/// // An embedding with equal entries does not depend on its selector.
/// let mut n: Node = "a[Yes: 1 + 1, No: 2] * x".parse().unwrap();
/// assert_eq!(fold(&mut n), Ok(()));
/// assert_eq!(n, "2 * x".parse().unwrap());
/// ```
pub fn fold(n: &mut Node) -> Result<(), FoldError> {
    let mut errors = Vec::new();
    n.walk_mut(Order::Post, &mut |n| {
        // An embedding whose entries are all the same expression has the
        // value of that expression for each variant. An expression with
        // `±` chooses its sign independently, so it is not folded.
        if let Node::Embed(e) = n {
            let (first, rest) = e
                .entries
                .split_first()
                .expect("an embedding has at least one entry");
            if rest.iter().all(|entry| entry == first) && !first.has_plus_or_minus() {
                *n = first.clone();
            }
            return;
        }
        let is_const_expr = match n {
            Node::Unary(Unary { val, .. }) => val.as_const().is_some(),
            Node::Binary(Binary { lhs, rhs, .. }) => {
                lhs.as_const().is_some() && rhs.as_const().is_some()
            }
            Node::Piecewise(p) => {
                p.iter_branches()
                    .all(|e| e.0.as_const().is_some() && e.1.as_const().is_some())
                    && p.else_branch().as_const().is_some()
            }
            Node::Const(_) | Node::Var(_) | Node::Embed(_) => false,
        };
        if !is_const_expr {
            return;
        }
        match n.finite_eval(&()) {
            Ok(v) => *n = Node::constant(v),
            // An expression with more than one value, such as `1 ± 1`, has
            // no single constant. It stays unchanged, and it is not an error.
            Err(EvalError::Multiple) => {}
            Err(e) => errors.push(e),
        }
    });

    let mut errors = errors.into_iter();
    match errors.next() {
        None => Ok(()),
        Some(first) => Err(FoldError {
            first,
            rest: errors.collect(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Node, Piecewise};

    #[test]
    fn unary() {
        let mut n = Node::try_from("--(5)").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("5").unwrap());
    }

    #[test]
    fn binary() {
        let mut n = Node::try_from("2 + 3").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("5").unwrap());
    }

    #[test]
    fn binary_multiple_solutions() {
        let mut n = Node::try_from("2 ± 1").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("2 ± 1").unwrap());
    }

    #[test]
    fn binary_bool() {
        let mut n = Node::try_from("true == false").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("false").unwrap());
    }

    #[test]
    fn chained() {
        let mut n = Node::try_from("2 + (3 * --2)").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("8").unwrap());
    }

    #[test]
    fn non_const() {
        let mut n = Node::try_from("2 + (3x / 2)").unwrap();
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("2 + (3x / 2)").unwrap());
    }

    #[test]
    fn piecewise() {
        let mut n: Node = Node::from(Piecewise::new(
            vec![(
                Node::try_from("x == 5").unwrap(),
                Node::try_from("x == y").unwrap(),
            )],
            Node::try_from("5").unwrap(),
        ));
        assert_eq!(fold(&mut n), Ok(()),);

        let mut n: Node = Node::from(Piecewise::new(
            vec![(
                Node::try_from("5").unwrap(),
                Node::try_from("true").unwrap(),
            )],
            Node::try_from("1").unwrap(),
        ));
        assert_eq!(fold(&mut n), Ok(()),);
        assert_eq!(n, Node::try_from("5").unwrap());
    }
}

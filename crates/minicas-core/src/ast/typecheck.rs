//! Implements typechecking of an AST.
use crate::Ty;
use crate::ast::{Binary, BinaryOp, Node, Piecewise, Unary, UnaryOp};

/// Describes issues with an AST due to invalid type + operation combinations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum TypeError {
    /// The unary operator does not accept an operand of this type.
    #[error("operator {0} does not accept an operand of type {ty}", ty = crate::ty::ty_name(.1))]
    UnaryIncompatible(UnaryOp, Option<Ty>),
    /// The binary operator does not accept operands of these types.
    #[error(
        "operator {0} does not accept operands of type {lhs} and {rhs}",
        lhs = crate::ty::ty_name(.1),
        rhs = crate::ty::ty_name(.2)
    )]
    BinaryIncompatible(BinaryOp, Option<Ty>, Option<Ty>),
    /// The condition of a piecewise arm is not a boolean. The `usize` is the
    /// index of the arm.
    #[error(
        "the condition of piecewise arm {0} has type {ty}, not bool",
        ty = crate::ty::ty_name(.1)
    )]
    PiecewiseCondNotBool(usize, Option<Ty>),
    /// Two branches of a piecewise expression have different types.
    #[error("the branches of a piecewise expression have different types: {0} and {1}")]
    PiecewiseDifferentBranchTypes(Ty, Ty),
}

/// Checks the expression for type errors.
///
/// # Errors
///
/// Returns the [TypeError] of the first node, in pre-order, whose operands
/// have types that the node does not accept.
///
/// ```
/// # use minicas_core::ast::{Node, TypeError, typecheck};
/// assert_eq!(typecheck(&"x + 1".parse().unwrap()), Ok(()));
/// assert!(matches!(
///     typecheck(&"(x < 1) + 1".parse().unwrap()),
///     Err(TypeError::BinaryIncompatible(..))
/// ));
/// ```
pub fn typecheck(n: &Node) -> Result<(), TypeError> {
    n.iter().try_for_each(check_node)
}

/// Checks the types of the direct subexpressions of one node.
fn check_node(n: &Node) -> Result<(), TypeError> {
    match n {
        Node::Unary(Unary { op, val }) if !op.descendant_compatible(val.returns()) => {
            Err(TypeError::UnaryIncompatible(*op, val.returns()))
        }
        Node::Binary(Binary { op, lhs, rhs })
            if !op.descendant_compatible(lhs.returns(), rhs.returns()) =>
        {
            Err(TypeError::BinaryIncompatible(
                *op,
                lhs.returns(),
                rhs.returns(),
            ))
        }
        Node::Piecewise(p) => check_piecewise(p),
        Node::Const(_) | Node::Var(_) | Node::Unary(_) | Node::Binary(_) => Ok(()),
    }
}

/// Checks that each condition of a piecewise function is a boolean, and that
/// each branch has the same type.
fn check_piecewise(p: &Piecewise) -> Result<(), TypeError> {
    let branch_ty =
        p.iter_branches()
            .enumerate()
            .try_fold(None, |branch_ty, (i, (body, condition))| {
                let condition_ty = condition.returns();
                if condition_ty != Some(Ty::Bool) {
                    return Err(TypeError::PiecewiseCondNotBool(i, condition_ty));
                }
                match (branch_ty, body.returns()) {
                    (Some(last), Some(ty)) if last != ty => {
                        Err(TypeError::PiecewiseDifferentBranchTypes(last, ty))
                    }
                    (None, ty) => Ok(ty),
                    (last, _) => Ok(last),
                }
            })?;
    match (branch_ty, p.else_branch().returns()) {
        (Some(branch_ty), Some(else_ty)) if branch_ty != else_ty => {
            Err(TypeError::PiecewiseDifferentBranchTypes(branch_ty, else_ty))
        }
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Node, Piecewise};

    #[test]
    fn basic() {
        assert_eq!(typecheck(&Node::try_from("5").unwrap()), Ok(()),);
        assert_eq!(typecheck(&Node::try_from("x").unwrap()), Ok(()),);
        assert_eq!(typecheck(&Node::try_from("true").unwrap()), Ok(()),);
        assert_eq!(typecheck(&Node::try_from("-5").unwrap()), Ok(()),);
        assert_eq!(typecheck(&Node::try_from("3 + 5 * 11").unwrap()), Ok(()),);

        assert_eq!(
            typecheck(&Node::try_from("true + 1").unwrap()),
            Err(TypeError::BinaryIncompatible(
                BinaryOp::Add,
                Some(Ty::Bool),
                Some(Ty::Rational)
            )),
        );
        assert_eq!(
            typecheck(&Node::try_from("2 * 3 + false").unwrap()),
            Err(TypeError::BinaryIncompatible(
                BinaryOp::Add,
                Some(Ty::Rational),
                Some(Ty::Bool),
            )),
        );

        // A predicate like equals returns a bool, even tho the variable type is not known
        assert_eq!(
            typecheck(&Node::try_from("5 + (x == y)").unwrap()),
            Err(TypeError::BinaryIncompatible(
                BinaryOp::Add,
                Some(Ty::Rational),
                Some(Ty::Bool),
            )),
        );
    }

    #[test]
    fn piecewise() {
        assert_eq!(
            typecheck(&Node::from(Piecewise::new(
                vec![],
                Node::try_from("x").unwrap()
            ))),
            Ok(()),
        );
        assert_eq!(
            typecheck(&Node::from(Piecewise::new(
                vec![(
                    Node::try_from("-x").unwrap(),
                    Node::try_from("false").unwrap()
                )],
                Node::try_from("x").unwrap()
            ))),
            Ok(()),
        );

        // Cond is not bool
        assert_eq!(
            typecheck(&Node::from(Piecewise::new(
                vec![(Node::try_from("-x").unwrap(), Node::try_from("5").unwrap())],
                Node::try_from("x").unwrap()
            ))),
            Err(TypeError::PiecewiseCondNotBool(0, Some(Ty::Rational))),
        );
        // Branch arms different types
        assert_eq!(
            typecheck(&Node::from(Piecewise::new(
                vec![
                    (
                        Node::try_from("-5").unwrap(),
                        Node::try_from("x == y").unwrap()
                    ),
                    (
                        Node::try_from("x == 5").unwrap(),
                        Node::try_from("x == y").unwrap()
                    )
                ],
                Node::try_from("x").unwrap()
            ))),
            Err(TypeError::PiecewiseDifferentBranchTypes(
                Ty::Rational,
                Ty::Bool
            )),
        );
        // Branch arms and else different types
        assert_eq!(
            typecheck(&Node::from(Piecewise::new(
                vec![(
                    Node::try_from("x == 5").unwrap(),
                    Node::try_from("x == y").unwrap()
                )],
                Node::try_from("5").unwrap()
            ))),
            Err(TypeError::PiecewiseDifferentBranchTypes(
                Ty::Bool,
                Ty::Rational
            )),
        );
    }

    #[test]
    fn error_message() {
        let err = typecheck(&Node::try_from("true + 1").unwrap()).unwrap_err();
        assert_eq!(
            err.to_string(),
            "operator + does not accept operands of type bool and rational"
        );
    }
}

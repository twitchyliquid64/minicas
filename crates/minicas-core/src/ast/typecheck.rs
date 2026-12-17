//! Implements typechecking of an AST.
use crate::Ty;
use crate::ast::{AstNode, Binary, BinaryOp, NodeInner, Unary, UnaryOp};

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

/// Checks an AST for type errors.
pub fn typecheck<N: AstNode>(n: &N) -> Result<(), TypeError> {
    let mut err = Ok(());
    n.walk(false, &mut |n| match n {
        NodeInner::Const(_) => true,
        NodeInner::Var(_) => true,

        NodeInner::Unary(Unary { op, val }) => {
            if !op.descendant_compatible(val.returns()) {
                err = Err(TypeError::UnaryIncompatible(*op, val.returns()));
                false
            } else {
                true
            }
        }

        NodeInner::Binary(Binary { op, lhs, rhs }) => {
            if !op.descendant_compatible(lhs.returns(), rhs.returns()) {
                err = Err(TypeError::BinaryIncompatible(
                    *op,
                    lhs.returns(),
                    rhs.returns(),
                ));
                false
            } else {
                true
            }
        }

        NodeInner::Piecewise(p) => {
            let mut arm_ty = None;
            for (i, (e, cond)) in p.iter_branches().enumerate() {
                let ret = cond.returns();
                if ret != Some(Ty::Bool) {
                    err = Err(TypeError::PiecewiseCondNotBool(i, ret));
                    return false;
                }

                match (arm_ty, e.returns()) {
                    (None, Some(b_ty)) => {
                        arm_ty = Some(b_ty);
                    }
                    (Some(last_ty), Some(b_ty)) if last_ty != b_ty => {
                        err = Err(TypeError::PiecewiseDifferentBranchTypes(last_ty, b_ty));
                        return false;
                    }
                    _ => {}
                };
            }

            if let (Some(arm_ty), Some(else_ty)) = (arm_ty, p.else_branch().returns()) {
                if arm_ty != else_ty {
                    err = Err(TypeError::PiecewiseDifferentBranchTypes(arm_ty, else_ty));
                    return false;
                }
            }
            true
        }
    });

    err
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
            typecheck(&NodeInner::from(Piecewise::new(
                vec![],
                Node::try_from("x").unwrap().into()
            ))),
            Ok(()),
        );
        assert_eq!(
            typecheck(&NodeInner::from(Piecewise::new(
                vec![(
                    Node::try_from("-x").unwrap().into(),
                    Node::try_from("false").unwrap().into()
                )],
                Node::try_from("x").unwrap().into()
            ))),
            Ok(()),
        );

        // Cond is not bool
        assert_eq!(
            typecheck(&NodeInner::from(Piecewise::new(
                vec![(
                    Node::try_from("-x").unwrap().into(),
                    Node::try_from("5").unwrap().into()
                )],
                Node::try_from("x").unwrap().into()
            ))),
            Err(TypeError::PiecewiseCondNotBool(0, Some(Ty::Rational))),
        );
        // Branch arms different types
        assert_eq!(
            typecheck(&NodeInner::from(Piecewise::new(
                vec![
                    (
                        Node::try_from("-5").unwrap().into(),
                        Node::try_from("x == y").unwrap().into()
                    ),
                    (
                        Node::try_from("x == 5").unwrap().into(),
                        Node::try_from("x == y").unwrap().into()
                    )
                ],
                Node::try_from("x").unwrap().into()
            ))),
            Err(TypeError::PiecewiseDifferentBranchTypes(
                Ty::Rational,
                Ty::Bool
            )),
        );
        // Branch arms and else different types
        assert_eq!(
            typecheck(&NodeInner::from(Piecewise::new(
                vec![(
                    Node::try_from("x == 5").unwrap().into(),
                    Node::try_from("x == y").unwrap().into()
                )],
                Node::try_from("5").unwrap().into()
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

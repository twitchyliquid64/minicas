//! Implements algorithms for rearranging an equation.
use crate::TyValue;
use crate::ast::{Binary, BinaryOp, Const, Node, Unary, UnaryOp};

/// An error when attempting to rearrange an equation.
#[derive(PartialEq, Eq, Clone, Debug, thiserror::Error)]
pub enum RaiseError {
    /// The equation contains an expression that the rearrangement does not
    /// support.
    #[error("the equation contains an expression that cannot be rearranged")]
    Unhandled,
    /// The target occurs in both operands of a binary operation.
    #[error("the target occurs in both operands of an operation")]
    BothTermsNotSupported,
    /// The target does not occur in the equation.
    #[error("the target does not occur in the equation")]
    TargetNotFound,
}

/// An operation to apply when rearranging a equation.
#[derive(PartialEq, Eq, Clone, Debug)]
enum ReverseOp {
    Multiply(Node),
    Divide(Node),
    Add(Node),
    Sub(Node),
    /// Subtracts the expression from the node: `n` becomes `i - n`.
    SubFrom(Node),
    /// Divides the node into the expression: `n` becomes `i / n`.
    DivideUnder(Node),
    Power(Node),
    Root(Node, bool),
}

impl ReverseOp {
    fn apply(ops: Vec<Self>, n: &mut Node) {
        for op in ops.into_iter().rev() {
            use ReverseOp::*;
            match op {
                Multiply(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::mul(old_n, i).into();
                }
                Divide(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::div(old_n, i).into();
                }
                Add(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::add(old_n, i).into();
                }
                Sub(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::sub(old_n, i).into();
                }
                SubFrom(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::sub(i, old_n).into();
                }
                DivideUnder(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::div(i, old_n).into();
                }
                Power(i) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = Binary::pow(old_n, i).into();
                }
                Root(i, pm) => {
                    let mut old_n = Node::constant(false);
                    std::mem::swap(&mut old_n, n);

                    *n = if pm {
                        Binary::plus_or_minus::<TyValue, Node>(
                            0.into(),
                            Binary::root(old_n, i).into(),
                        )
                        .into()
                    } else {
                        Binary::root(old_n, i).into()
                    };
                }
            }
        }
    }
}

/// Attempts to rearrange an equality equation to make the given target the subject.
///
/// `rhs` must contain an expression containing the target. `lhs` will be mutated.
///
/// ```
/// # use minicas_core::ast::*;
/// // Rearrange: y = 3x + 2 (for x)
/// let mut lhs = Node::var("y");
/// make_subject(
///     &mut lhs,
///     &Node::try_from("3x + 2").unwrap(),
///     &Node::try_from("x").unwrap()
/// ).unwrap();
/// assert_eq!(lhs, Node::try_from("(y-2) / 3").unwrap());
/// ```
///
/// # Errors
///
/// Returns [RaiseError::TargetNotFound] if `rhs` does not contain the target.
///
/// Returns [RaiseError::BothTermsNotSupported] if the target occurs in both
/// operands of an operation.
///
/// Returns [RaiseError::Unhandled] if the target occurs in an expression
/// that the rearrangement does not support, such as an exponent, the index
/// of a root, an operand of `max` or the operand of a sine.
pub fn make_subject(lhs: &mut Node, rhs: &Node, target: &Node) -> Result<(), RaiseError> {
    match raise_for(rhs, target)? {
        None => Err(RaiseError::TargetNotFound),
        Some(ops) => {
            ReverseOp::apply(ops, lhs);
            Ok(())
        }
    }
}

/// Computes the set of operations needed to make the target
/// the subject of the expression.
fn raise_for(n: &Node, target: &Node) -> Result<Option<Vec<ReverseOp>>, RaiseError> {
    if n == target {
        return Ok(Some(Vec::with_capacity(6)));
    }

    match n {
        Node::Unary(Unary {
            op: UnaryOp::Negate,
            val,
        }) => {
            let o = raise_for(val, target)?;
            match o {
                None => Ok(None),
                Some(mut ops) => {
                    ops.push(ReverseOp::Multiply(
                        Unary::negate(Node::constant::<TyValue>(1.into())).into(),
                    ));
                    Ok(Some(ops))
                }
            }
        }

        Node::Binary(Binary {
            op: BinaryOp::Add,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                (Some(mut ops), _) => {
                    ops.push(ReverseOp::Sub(rhs.as_ref().clone()));
                    Ok(Some(ops))
                }
                (_, Some(mut ops)) => {
                    ops.push(ReverseOp::Sub(lhs.as_ref().clone()));
                    Ok(Some(ops))
                }
            }
        }

        Node::Binary(Binary {
            op: BinaryOp::Sub,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                (Some(mut ops), _) => {
                    ops.push(ReverseOp::Add(rhs.as_ref().clone()));
                    Ok(Some(ops))
                }
                (_, Some(mut ops)) => {
                    // The inverse of `lhs - n` is `lhs - n`.
                    ops.push(ReverseOp::SubFrom(lhs.as_ref().clone()));
                    Ok(Some(ops))
                }
            }
        }

        Node::Binary(Binary {
            op: BinaryOp::Mul,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                (Some(mut ops), _) => {
                    ops.push(ReverseOp::Divide(rhs.as_ref().clone()));
                    Ok(Some(ops))
                }
                (_, Some(mut ops)) => {
                    ops.push(ReverseOp::Divide(lhs.as_ref().clone()));
                    Ok(Some(ops))
                }
            }
        }

        Node::Binary(Binary {
            op: BinaryOp::Div,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                (Some(mut ops), _) => {
                    ops.push(ReverseOp::Multiply(rhs.as_ref().clone()));
                    Ok(Some(ops))
                }
                (_, Some(mut ops)) => {
                    // The inverse of `lhs / n` is `lhs / n`.
                    ops.push(ReverseOp::DivideUnder(lhs.as_ref().clone()));
                    Ok(Some(ops))
                }
            }
        }

        Node::Binary(Binary {
            op: BinaryOp::Pow,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                // The rearrangement does not support a target in the
                // exponent.
                (_, Some(_)) => Err(RaiseError::Unhandled),
                (Some(mut ops), _) => {
                    use num::Integer;
                    // The inverse of an even power has two roots, `±`.
                    // An exponent that is not a constant even integer has
                    // one root.
                    let even = matches!(
                        &**rhs,
                        Node::Const(Const(TyValue::Rational(v)))
                            if v.is_integer() && v.to_integer().is_even()
                    );
                    ops.push(ReverseOp::Root(rhs.as_ref().clone(), even));
                    Ok(Some(ops))
                }
            }
        }
        Node::Binary(Binary {
            op: BinaryOp::Root,
            lhs,
            rhs,
        }) => {
            let l = raise_for(lhs, target)?;
            let r = raise_for(rhs, target)?;
            match (l, r) {
                (Some(_), Some(_)) => Err(RaiseError::BothTermsNotSupported),
                (None, None) => Ok(None),
                // The rearrangement does not support a target in the
                // index of the root.
                (_, Some(_)) => Err(RaiseError::Unhandled),
                (Some(mut ops), _) => {
                    ops.push(ReverseOp::Power(rhs.as_ref().clone()));
                    Ok(Some(ops))
                }
            }
        }

        Node::Const(_) | Node::Var(_) => Ok(None),
        // An unsupported expression that contains the target prevents the
        // rearrangement. One that does not contain the target moves to the
        // other side of the equation as a whole.
        _ if n.iter().any(|sub| sub == target) => Err(RaiseError::Unhandled),
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Node;

    #[test]
    fn raise_for_basic() {
        assert_eq!(
            raise_for(&Node::try_from("x").unwrap(), &Node::try_from("x").unwrap()),
            Ok(Some(vec![]))
        );
        assert_eq!(
            raise_for(
                &Node::try_from("-x").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Multiply(
                Node::try_from("-1").unwrap()
            )]))
        );

        assert_eq!(
            raise_for(
                &Node::try_from("x + y").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Sub(Node::try_from("y").unwrap())]))
        );
        assert_eq!(
            raise_for(
                &Node::try_from("y + x").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Sub(Node::try_from("y").unwrap())]))
        );
        assert_eq!(
            raise_for(
                &Node::try_from("x * y").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Divide(Node::try_from("y").unwrap())]))
        );
        assert_eq!(
            raise_for(
                &Node::try_from("pow(x, 2)").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Root(
                Node::try_from("2").unwrap(),
                true,
            )]))
        );

        assert_eq!(
            raise_for(
                &Node::try_from("x * (y-5)").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![ReverseOp::Divide(
                Node::try_from("y-5").unwrap()
            ),]))
        );
    }

    #[test]
    fn raise_for_chained() {
        assert_eq!(
            raise_for(
                &Node::try_from("(x-6) * y").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![
                ReverseOp::Add(Node::try_from("6").unwrap()),
                ReverseOp::Divide(Node::try_from("y").unwrap()),
            ]))
        );

        assert_eq!(
            raise_for(
                &Node::try_from("(x-6) / y").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(Some(vec![
                ReverseOp::Add(Node::try_from("6").unwrap()),
                ReverseOp::Multiply(Node::try_from("y").unwrap()),
            ]))
        );
    }

    #[test]
    fn make_subject_basic() {
        let mut lhs = Node::constant::<TyValue>(0.into());
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("y").unwrap(),
                &Node::try_from("y").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("0").unwrap());

        let mut lhs = Node::constant::<TyValue>(0.into());
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("y + 5").unwrap(),
                &Node::try_from("y").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("0-5").unwrap());

        let mut lhs = Node::var("y");
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("3x + 2").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("(y-2) / 3").unwrap());

        let mut lhs = Node::var("y");
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("sqrt(x)").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("pow(y, 2)").unwrap());
    }

    /// Rearranges `y = rhs` for `x` and returns the new expression for `x`.
    fn solve_for_x(rhs: &str) -> Result<Node, RaiseError> {
        let mut lhs = Node::var("y");
        make_subject(&mut lhs, &Node::try_from(rhs).unwrap(), &Node::var("x")).map(|()| lhs)
    }

    #[test]
    fn make_subject_target_in_right_operand() {
        [
            ("a - x", "a - y"),
            ("a / x", "a / y"),
            ("a - 2 * x", "(a - y) / 2"),
            ("a / (b + x)", "a / y - b"),
            ("b - a / x", "a / (b - y)"),
        ]
        .into_iter()
        .for_each(|(rhs, want)| {
            assert_eq!(
                solve_for_x(rhs),
                Ok(Node::try_from(want).unwrap()),
                "y = {rhs}"
            );
        });
    }

    #[test]
    fn make_subject_round_trip() {
        [
            "x - a",
            "a - x",
            "x / a",
            "a / x",
            "a - 2 * x",
            "a / (b + x)",
            "b - a / x",
            "a - (b - x)",
            "a / (b / x)",
            "-x * a + b",
            "x + |z|",
            "x * max(a, b)",
            "min(a, z) - x / |z|",
        ]
        .into_iter()
        .for_each(|rhs| {
            let vars = [("a", 7.into()), ("b", 3.into()), ("z", (-5).into())];
            let x: TyValue = 2.into();
            let y = Node::try_from(rhs)
                .unwrap()
                .finite_eval(
                    &vars
                        .iter()
                        .cloned()
                        .chain([("x", x.clone())])
                        .collect::<Vec<_>>()[..],
                )
                .unwrap();

            let solved = solve_for_x(rhs).unwrap();
            assert_eq!(
                solved.finite_eval(&vars.into_iter().chain([("y", y)]).collect::<Vec<_>>()[..]),
                Ok(x),
                "y = {rhs} gives x = {solved}"
            );
        });
    }

    #[test]
    fn make_subject_moves_unsupported_expression_without_target() {
        assert_eq!(
            solve_for_x("x + |z|"),
            Ok(Node::try_from("y - |z|").unwrap())
        );
        assert_eq!(
            solve_for_x("x * max(a, b)"),
            Ok(Node::try_from("y / max(a, b)").unwrap())
        );
    }

    #[test]
    fn make_subject_target_in_unsupported_expression() {
        [
            "pow(2, x)",
            "root(2, x)",
            "|x|",
            "a + max(x, b)",
            "sin(x)",
            "rem(x, 3)",
            "rem(3, x)",
            "2 * cos(x + 1)",
        ]
        .into_iter()
        .for_each(|rhs| assert_eq!(solve_for_x(rhs), Err(RaiseError::Unhandled), "y = {rhs}"));
    }

    #[test]
    fn make_subject_target_not_found() {
        ["a + b", "a + |z|", "pow(a, 2)"]
            .into_iter()
            .for_each(|rhs| {
                assert_eq!(
                    solve_for_x(rhs),
                    Err(RaiseError::TargetNotFound),
                    "y = {rhs}"
                )
            });
    }

    #[test]
    fn make_subject_pows() {
        let mut lhs = Node::constant::<TyValue>(4.into());
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("pow(x, 2)").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("0 ± sqrt(4)").unwrap());
        let mut lhs = Node::constant::<TyValue>(99.into());
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("pow(x, 5)").unwrap(),
                &Node::try_from("x").unwrap()
            ),
            Ok(())
        );
        assert_eq!(lhs, Node::try_from("root(99, 5)").unwrap());
    }

    #[test]
    fn make_subject_distance_formula() {
        // distance formula
        // d                            = sqrt( (x2 - x1)^2 + (y2 - y1)^2 )
        // d^2                          = (x2 - x1)^2 + (y2 - y1)^2
        // d^2 - (y2 - y1)^2            = (x2 - x1)^2
        // sqrt(d^2 - (y2 - y1)^2)      =  x2 - x1
        // sqrt(d^2 - (y2 - y1)^2) + x1 =  x2
        let mut lhs = Node::var("d");
        assert_eq!(
            make_subject(
                &mut lhs,
                &Node::try_from("sqrt(pow(x2 - x1, 2) + pow(y2 - y1, 2))").unwrap(),
                &Node::try_from("x2").unwrap()
            ),
            Ok(())
        );
        assert_eq!(
            lhs,
            Node::try_from("0 ± sqrt(pow(d, 2) - pow(y2 - y1, 2)) + x1").unwrap(),
            "mismatch, got: {}\n",
            lhs
        );
    }
}

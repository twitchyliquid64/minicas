use crate::ast::{EvalContext, EvalContextInterval, EvalError, EvalIter, IntervalIter, Node};
use crate::{Ty, TyValue};
use std::fmt;

/// AST object representing a piecewise expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Piecewise {
    pub r#if: Vec<(Node, Node)>,
    pub r#else: Box<Node>,
}

impl Piecewise {
    /// Constructs a new piecewise expression.
    pub fn new(r#if: Vec<(Node, Node)>, r#else: Node) -> Self {
        Self {
            r#if,
            r#else: Box::new(r#else),
        }
    }

    /// Returns the type of the constant value.
    pub(crate) fn returns(&self) -> Option<Ty> {
        self.r#else.returns()
    }

    /// Iterates over the conditional branches of the piecewise function.
    pub fn iter_branches(&self) -> impl Iterator<Item = &(Node, Node)> {
        self.r#if.iter()
    }

    /// Mutably iterates over the conditional branches of the piecewise function.
    pub fn iter_branches_mut(&mut self) -> impl Iterator<Item = &mut (Node, Node)> {
        self.r#if.iter_mut()
    }

    /// Returns a reference to the otherwise path of the expression.
    pub fn else_branch(&self) -> &Node {
        &self.r#else
    }
    /// Returns a mutable reference to the otherwise path of the expression.
    pub fn else_branch_mut(&mut self) -> &mut Node {
        &mut self.r#else
    }

    /// Computes a single finite solution, if possible.
    pub(crate) fn finite_eval<C: EvalContext + ?Sized>(&self, c: &C) -> Result<TyValue, EvalError> {
        for (e, cond) in self.r#if.iter() {
            match cond.finite_eval(c)? {
                TyValue::Bool(true) => {
                    return e.finite_eval(c);
                }
                TyValue::Bool(false) => {}
                v => {
                    return Err(EvalError::UnexpectedType(vec![v.ty()]));
                }
            }
        }
        self.r#else.finite_eval(c)
    }

    pub(crate) fn eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<EvalIter<'_>, EvalError> {
        for (e, cond) in self.r#if.iter() {
            match cond.finite_eval(ctx)? {
                TyValue::Bool(true) => {
                    return e.eval(ctx);
                }
                TyValue::Bool(false) => {}
                v => {
                    return Err(EvalError::UnexpectedType(vec![v.ty()]));
                }
            }
        }
        self.r#else.eval(ctx)
    }

    pub(crate) fn eval_interval<C: EvalContextInterval + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<IntervalIter<'_>, EvalError> {
        for (e, cond) in self.r#if.iter() {
            match cond
                .eval_interval(ctx)?
                .next()
                .expect("an interval evaluation gives at least one interval")
            {
                Ok((TyValue::Bool(true), _)) => {
                    return e.eval_interval(ctx);
                }
                Ok((TyValue::Bool(false), _)) => {}
                Ok(v) => {
                    return Err(EvalError::UnexpectedType(vec![v.0.ty()]));
                }
                Err(e) => {
                    return Err(e);
                }
            }
        }
        self.r#else.eval_interval(ctx)
    }
}

impl fmt::Display for Piecewise {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{")?;
        for (e, cond) in self.r#if.iter() {
            write!(f, "{} if {}; ", e, cond)?;
        }

        write!(f, "otherwise {}}}", self.r#else)
    }
}

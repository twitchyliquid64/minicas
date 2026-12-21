//! Internals of minicas, a small computer algebra system.
//!
//! An expression is an [ast::Node]. Parse an expression from text, or build
//! it with the constructors and the arithmetic operators:
//!
//! ```
//! use minicas_core::ast::Node;
//!
//! let parsed: Node = "5x * 2 + 1".parse().unwrap();
//! let built = 5 * Node::var("x") * 2 + 1;
//! assert_eq!(parsed, built);
//! ```
//!
//! Evaluate an expression with values for its variables, or with intervals
//! for its variables:
//!
//! ```
//! # use minicas_core::ast::Node;
//! let n: Node = "{x if x > y; otherwise y}".parse().unwrap();
//! assert_eq!(n.finite_eval(&[("x", 42.into()), ("y", 4.into())]), Ok(42.into()));
//!
//! let n: Node = "x - 2y".parse().unwrap();
//! let intervals: Result<Vec<_>, _> = n
//!     .eval_interval(&[("x", (1.into(), 2.into())), ("y", (5.into(), 6.into()))])
//!     .unwrap()
//!     .collect();
//! assert_eq!(intervals, Ok(vec![((-11).into(), (-8).into())]));
//! ```
//!
//! The [ast] module also has algorithms that change an expression:
//!
//! ```
//! use minicas_core::ast::{Node, fold, make_subject};
//!
//! // Rearrange d = sqrt(pow(x2 - x1, 2) + pow(y2 - y1, 2)) for x2.
//! let mut lhs = Node::var("d");
//! make_subject(
//!     &mut lhs,
//!     &"sqrt(pow(x2 - x1, 2) + pow(y2 - y1, 2))".parse().unwrap(),
//!     &Node::var("x2"),
//! )
//! .unwrap();
//! assert_eq!(lhs, "0 ± sqrt(pow(d, 2) - pow(y2 - y1, 2)) + x1".parse().unwrap());
//!
//! // Constant folding.
//! let mut n: Node = "x + (3 * --2)".parse().unwrap();
//! assert_eq!(fold(&mut n), Ok(()));
//! assert_eq!(n, "x + 6".parse().unwrap());
//! ```

pub mod ast;
mod ty;
pub use ty::{EnumTy, EnumTyError, NonFiniteFloat, Ty, TyValue, Variant};

pub mod pred;

pub mod rules;

mod path;
pub use path::Path;

#[cfg(test)]
mod testing;

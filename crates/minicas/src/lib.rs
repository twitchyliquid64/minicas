//! A small computer algebra system. It parses, evaluates, simplifies and
//! rearranges algebraic expressions. Values are exact rational numbers or
//! booleans.
//!
//! An expression is a [Node](prelude::Node). Parse an expression from text,
//! or build it with the constructors and the arithmetic operators:
//!
//! ```
//! use minicas::prelude::*;
//!
//! let parsed: Node = "3 * (x + 1)".parse().unwrap();
//! let built = 3 * (Node::var("x") + 1);
//! assert_eq!(parsed, built);
//! ```
//!
//! Evaluate an expression with values for its variables, or with intervals
//! for its variables:
//!
//! ```
//! use minicas::prelude::*;
//!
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
//! Simplify an expression, and use the other algorithms in [algs]:
//!
//! ```
//! use minicas::prelude::*;
//! use minicas::algs::{fold, make_subject};
//!
//! let mut n: Node = "x + 3x - 2 + 5".parse().unwrap();
//! simplify(&mut n).unwrap();
//! assert_eq!(n, "4x + 3".parse().unwrap());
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
//! fold(&mut n).unwrap();
//! assert_eq!(n, "x + 6".parse().unwrap());
//! ```
//!
//! [core] is the `minicas-core` crate: the expression type, evaluation and
//! the rule engine. [rules] is the `minicas-crs` crate: the rewrite rules
//! and [simplify](rules::simplify). [stats] is the `minicas-stats` crate:
//! statistics for each node of an expression over a batch of samples, and
//! the algorithms that use them to fit and to change an expression.
//!
//! ```
//! use minicas::prelude::*;
//! use minicas::stats::{BatchTrace, Batch, FitOptions, fit_constants};
//!
//! let n: Node = "1 * x + 0".parse().unwrap();
//! let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0])])
//!     .unwrap()
//!     .with_targets(vec![1.0, 3.0, 5.0, 7.0])
//!     .unwrap();
//! let report = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
//! assert_eq!(report.expr, "2 * x + 1".parse().unwrap());
//! ```

pub use minicas_core as core;
pub use minicas_crs as rules;
pub use minicas_stats as stats;

/// The items that most programs use: the expression type, its values,
/// simplification and expansion.
pub mod prelude {
    pub use crate::core::TyValue;
    pub use crate::core::ast::Node;
    pub use crate::rules::{RuleSet, expand, simplify, simplify_with};
}

/// The algorithms that change or check an expression, and their errors.
pub mod algs {
    pub use crate::core::ast::{
        Coefficients, EvalError, FoldError, ParseError, RaiseError, TypeError, collect_like_terms,
        collect_like_terms_with, fold, make_subject, typecheck,
    };
    pub use crate::rules::{
        Cancellation, RuleSet, SimplifyError, SimplifyOptions, UnknownRuleError, expand, simplify,
        simplify_with,
    };
}

/// Runs the examples in the README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
pub struct ReadmeDoctests;

#[cfg(test)]
#[test]
fn smoke_test() {
    use crate::prelude::*;

    let mut n = Node::try_from("5x -- 2x").unwrap();
    simplify(&mut n).unwrap();
    assert_eq!(n, Node::try_from("7x").unwrap());

    let mut n = Node::try_from("5x * 2x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());
    assert_eq!(n.finite_eval(&vec![("x", 3.into())]), Ok(90.into()));
}

//! Statistics for each node of a minicas expression over a batch of
//! samples, and the algorithms that use them.
//!
//! [ExprStats::collect] evaluates an expression for each sample of a
//! [Batch]. It records, for each node, the distribution of the values, the
//! errors, the selected branches, and the effect of the node on the error
//! of the expression against a target.
//!
//! ```
//! use minicas_core::ast::Node;
//! use minicas_stats::{Batch, ExprStats, Loss};
//!
//! let n: Node = "3 * x + 1".parse().unwrap();
//! let batch = Batch::new([("x", vec![0.0, 1.0, 2.0, 3.0])])
//!     .unwrap()
//!     .with_targets(vec![1.0, 5.0, 9.0, 13.0])
//!     .unwrap();
//! let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);
//!
//! // The node `3 * x`.
//! let product = stats.node(stats.index().id_at([0]).unwrap()).unwrap();
//! assert_eq!(product.values().mean(), Some(4.5));
//! // The residual grows with the value of the node, so the node is too
//! // small by a factor.
//! assert!(product.residual_correlation().unwrap() > 0.99);
//! let fit = product.affine_fit().unwrap();
//! assert!((fit.scale - 1.0 / 3.0).abs() < 1e-9 && fit.offset.abs() < 1e-9);
//! ```
//!
//! The statistics support these algorithms:
//!
//! - [fit_constants] fits the constants to the targets with a gradient
//!   method.
//! - [rank_blame] and [affine_corrections] find the nodes where an offset
//!   and a scale remove the most error.
//! - [residual_splits] finds the nodes where the error changes sign.
//! - [tune_thresholds] moves the constants of comparisons, which have no
//!   gradient.
//! - [prune] removes the parts that the batch does not use.
//! - [health] and [select_form] find numerical problems and choose
//!   between equivalent forms.
//! - [log_space_candidates] finds the constants to fit by a factor.
//! - [resample_weights] and [Batch::resample] draw the next batch from
//!   the samples with the most information.
//!
//! Evaluation is exact and uses rational numbers. The statistics are
//! floats.

mod batch;
pub use batch::{Batch, BatchError};
mod moments;
pub use moments::Moments;
mod histogram;
pub use histogram::{BinKey, BinnedMean, Histogram};
mod pass;
pub use pass::ErrorKind;
mod stats;
pub use stats::{AffineFit, Distinct, ExprStats, Loss, MergeError, NodeStats, interval_range};
mod fit;
pub use fit::{
    FitError, FitOptions, FitReport, Method, Parameters, fit_constants, fittable_constants,
};
mod strategy;
pub use strategy::{
    Blame, FormScore, HealthLimits, Proposal, ProposalKind, ResidualSplit, StrategyError, Warning,
    WarningKind, affine_corrections, health, log_space_candidates, prune, rank_blame,
    resample_weights, residual_splits, select_form, tune_thresholds,
};

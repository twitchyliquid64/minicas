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
//! - [curvature_blame] finds the nodes where a square of the value removes
//!   error that an offset and a scale do not remove.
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
//! Each evaluation of a batch uses floats. The values of an expression
//! are exact rational numbers, so a result for a batch can differ from the
//! exact value by the rounding error. [ExprStats::collect] evaluates with
//! `f64`.
//!
//! [constant_significance] gives the uncertainty of each fitted constant,
//! and [snap_constants] replaces a constant with a simple number if the
//! loss stays almost the same.
//!
//! [StructureKey] and [StructureSignature] compare the structures of two
//! expressions without the values of the coefficients, for a search that
//! keeps different structures.
//!
//! [dependences] evaluates a limited number of samples of the batch, and
//! finds the subexpressions that fit the targets better if they depend on
//! a different variable or subexpression.
//!
//! [fit_constants], [tune_thresholds], [resample_weights] and
//! [redundant_directions] each read a [BatchTrace]:
//! one evaluation of the batch with floats, which the functions share.
//! [BatchTrace::collect] evaluates with `f64`, and
//! [BatchTrace::collect_as] with the float type that the caller selects.
//! [fit_constants] and [tune_thresholds] also evaluate the batch many
//! times with different constants. They use a
//! [Program]: the structure of an expression without the values of its
//! constants. A [Program] is built one time, and its [Evaluator] evaluates
//! each sample with the constants that the caller gives. The same types
//! are available for a loop of your own. The float type is a parameter
//! ([Float]): `f64` or `f32`.
//!
//! An [Evaluator] evaluates one sample at a time. A [BlockEvaluator]
//! evaluates the same program for blocks of samples, which is faster for a
//! loop that evaluates each sample of the batch. It also gives the
//! derivative of the root with respect to selected nodes, and
//! [BlockEvaluator::set_column] replaces the values of a variable between
//! two evaluations.
//!
//! ```
//! use minicas_core::ast::Node;
//! use minicas_stats::{Batch, Program};
//!
//! // The target is 3x. Fit the constant with gradient descent.
//! let n: Node = "1 * x".parse().unwrap();
//! let batch = Batch::new([("x", vec![1.0, 2.0, 3.0])])
//!     .unwrap()
//!     .with_targets(vec![3.0, 6.0, 9.0])
//!     .unwrap();
//! let program = Program::new(&n);
//! let constant = program.constant_ids()[0];
//! let mut evaluator = program.evaluator::<f32>(&batch);
//! let mut constants: Vec<f32> = program.constants(&n).unwrap();
//! for _ in 0..100 {
//!     // The gradient of the loss with respect to the constant.
//!     let gradient: f32 = (0..evaluator.sample_count())
//!         .filter_map(|row| {
//!             let backward = evaluator.forward(row, &constants)?.backward();
//!             Some(-backward.residual()? * backward.sensitivity(constant)?)
//!         })
//!         .sum();
//!     constants[0] -= 0.05 * gradient;
//! }
//! assert_eq!(program.with_constants(&n, &constants), Ok("3 * x".parse().unwrap()));
//! ```

mod batch;
pub use batch::{Batch, BatchError};
mod moments;
pub use moments::Moments;
mod histogram;
pub use histogram::{BinKey, BinnedMean, Histogram};
mod float;
pub use float::Float;
mod program;
pub use program::{ErrorKind, NodeValue, Program, ProgramError};
mod block;
pub use block::{Block, BlockEvaluator, ColumnError, Pass};
mod eval;
pub use eval::{Backward, Evaluator, Forward};
mod stats;
pub use stats::{
    AffineFit, Distinct, ExprStats, Loss, MergeError, NodeStats, QuadraticFit, interval_range,
};
mod trace;
pub use trace::BatchTrace;
mod fit;
pub use fit::{
    FitError, FitOptions, FitReport, Gauge, Method, Parameter, Parameters, Scale, fit_constants,
    fittable_constants,
};
mod redundancy;
pub use redundancy::{RedundancyOptions, RedundantDirection, redundant_directions};
mod dependence;
pub use dependence::{
    Dependence, DependenceError, DependenceForm, DependenceOptions, Regressor, Regressors, Targets,
    dependences,
};
mod structure;
pub use structure::{StructureKey, StructureSignature};
mod significance;
pub use significance::{
    ConstantSignificance, Snap, SnapLimit, SnapOptions, SnapReport, constant_significance,
    snap_constants,
};
mod strategy;
pub use strategy::{
    Blame, ConstantForm, FormScore, HealthLimits, Proposal, ProposalKind, PruneOptions,
    ResidualSplit, StrategyError, Warning, WarningKind, affine_corrections, curvature_blame,
    health, log_space_candidates, prune, rank_blame, resample_weights, residual_splits,
    select_form, tune_thresholds,
};

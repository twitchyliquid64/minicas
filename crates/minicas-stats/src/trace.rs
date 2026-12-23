//! The float evaluation of an expression for each sample of a batch.
use crate::batch::Batch;
use crate::block::{BlockEvaluator, Pass};
use crate::float::Float;
use crate::moments::Moments;
use crate::program::{Op, Program};
use crate::stats::Loss;
use minicas_core::ast::{BinaryOp, Node, NodeId};

/// The results of one sample that a [BatchTrace] keeps.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Sample<F> {
    /// The value of the root, or `None` if the root has no real value.
    root: Option<F>,
    /// The target minus the value of the root.
    residual: Option<F>,
    /// The end of the derivatives of the sample in
    /// [BatchTrace::derivatives]. They start at the end of the sample
    /// before.
    derivatives_end: usize,
}

/// The results of one sample of a [BatchTrace].
#[derive(Debug, Clone, Copy)]
pub(crate) struct Row<'a, F> {
    /// The value of the root, or `None` if the root has no real value.
    pub(crate) root: Option<F>,
    /// The target minus the value of the root.
    pub(crate) residual: Option<F>,
    /// The margin of each comparison in [BatchTrace::comparisons]: the
    /// left operand minus the right operand. `None` for a comparison that
    /// the sample does not evaluate.
    pub(crate) margins: &'a [Option<F>],
    /// The position of each constant that has an effect on the sample in
    /// the constants of the program, and the derivative of the root with
    /// respect to it.
    pub(crate) derivatives: &'a [(usize, F)],
}

/// The float evaluation of an expression for each sample of a batch: the
/// residual, the margin of each comparison, and the derivative of the root
/// with respect to each constant.
///
/// [BatchTrace::collect] evaluates the batch one time with `f64` floats,
/// and [BatchTrace::collect_as] with the float type `F`.
/// [fit_constants](crate::fit_constants),
/// [resample_weights](crate::resample_weights),
/// [tune_thresholds](crate::tune_thresholds) and
/// [redundant_directions](crate::redundant_directions) read the trace, so
/// they share that evaluation. A function that evaluates the batch again
/// uses the float type of the trace. The trace is for the constants of the
/// expression. Collect a new trace after the expression changes.
///
/// [ExprStats](crate::ExprStats) also evaluates the batch with floats. It
/// keeps statistics of each node, not the results of each sample.
///
/// ```
/// # use minicas_core::ast::Node;
/// # use minicas_stats::{
/// #     Batch, BatchTrace, FitOptions, Loss, RedundancyOptions, fit_constants,
/// #     redundant_directions, resample_weights, tune_thresholds,
/// # };
/// let n: Node = "{2 * (3 * x) if x < 0; otherwise 10}".parse().unwrap();
/// let batch = Batch::new([("x", vec![-2.0, -1.0, 1.0, 2.0])])
///     .unwrap()
///     .with_targets(vec![-12.0, -6.0, -6.0, 10.0])
///     .unwrap();
///
/// // One evaluation of the batch.
/// let trace = BatchTrace::collect(&n, &batch);
/// assert_eq!(trace.residuals().collect::<Vec<_>>(), vec![Some(0.0), Some(0.0), Some(-16.0), Some(0.0)]);
/// assert_eq!(trace.mean_loss(Loss::SquaredError), Some(32.0));
///
/// // These functions do not evaluate the expression again.
/// assert_eq!(resample_weights(&trace, 0.0), vec![0.0, 0.0, 4.0, 0.0]);
/// let directions = redundant_directions(&trace, &RedundancyOptions::default()).unwrap();
/// assert_eq!(directions.len(), 1);
///
/// // These functions evaluate only their candidates: the thresholds, and
/// // the constants of each step of the fit.
/// let proposals = tune_thresholds(&trace, Loss::SquaredError).unwrap();
/// assert_eq!(
///     proposals[0].apply(&n),
///     Some("{2 * (3 * x) if x < 1.5; otherwise 10}".parse().unwrap())
/// );
/// let report = fit_constants(&trace, &FitOptions::default()).unwrap();
/// assert_eq!(report.initial_loss, 32.0);
/// assert!(report.final_loss < report.initial_loss);
///
/// // A trace with `f32` floats uses half of the memory for each value.
/// let single = BatchTrace::<f32>::collect_as(&n, &batch);
/// assert_eq!(single.residuals().nth(2), Some(Some(-16.0f32)));
/// ```
#[derive(Debug, Clone)]
pub struct BatchTrace<'a, F> {
    expr: &'a Node,
    batch: &'a Batch,
    program: Program,
    /// The value of each constant of the program.
    constants: Vec<f64>,
    /// The identifier of each comparison, in pre-order.
    comparisons: Vec<NodeId>,
    samples: Vec<Sample<F>>,
    /// The margin of each comparison for each sample. The margins of one
    /// sample are adjacent, in the order of `comparisons`.
    margins: Vec<Option<F>>,
    /// The derivatives of each sample. See [Row::derivatives]. The
    /// derivatives of one sample are adjacent.
    derivatives: Vec<(usize, F)>,
}

impl<'a> BatchTrace<'a, f64> {
    /// Evaluates the expression for each sample of the batch with `f64`
    /// floats, and returns the results. See [BatchTrace::collect_as].
    pub fn collect(expr: &'a Node, batch: &'a Batch) -> Self {
        Self::collect_as(expr, batch)
    }
}

impl<'a, F: Float> BatchTrace<'a, F> {
    /// Evaluates the expression for each sample of the batch with floats
    /// of the type `F`, and returns the results.
    ///
    /// A sample for which the expression has no real value has no
    /// residual and no derivatives. If the batch has no targets, no sample
    /// has a residual.
    pub fn collect_as(expr: &'a Node, batch: &'a Batch) -> Self {
        let program = Program::new(expr);
        let constants: Vec<f64> = program
            .constants(expr)
            .expect("the program is the program of the expression");
        let comparisons: Vec<NodeId> = program
            .ops()
            .filter(|(_, op)| matches!(op, Op::Binary(BinaryOp::Cmp(_))))
            .map(|(id, _)| id)
            .collect();
        let sample_count = batch.sample_count();
        let width = comparisons.len();
        let mut samples = Vec::with_capacity(sample_count);
        let mut margins = vec![None; sample_count * width];
        let mut derivatives = Vec::new();
        {
            let floats: Vec<F> = constants.iter().map(|c| F::from_f64(*c)).collect();
            // The buffer for the margins of one comparison for one block.
            let mut column = Vec::new();
            BlockEvaluator::<F>::new(&program, batch).each_block(
                &floats,
                Pass::Backward,
                |block| {
                    let first = samples.len();
                    for (position, comparison) in comparisons.iter().enumerate() {
                        block.margins(*comparison, &mut column);
                        margins[first * width + position..]
                            .iter_mut()
                            .step_by(width)
                            .zip(&column)
                            .for_each(|(out, margin)| *out = *margin);
                    }
                    samples.extend((0..block.len()).map(|row| {
                        // A sample for which the root has no real value has
                        // no derivatives.
                        block.derivatives(row, &mut derivatives);
                        Sample {
                            root: block.root(row),
                            residual: block.residual(row),
                            derivatives_end: derivatives.len(),
                        }
                    }));
                    // The first block gives an estimate of the number of
                    // derivatives of the batch. One allocation of that size
                    // is faster than the growth of the buffer in steps.
                    if first == 0 {
                        let blocks = sample_count.div_ceil(block.len().max(1));
                        derivatives.reserve(derivatives.len() * (blocks - 1));
                    }
                },
            );
        }
        Self {
            expr,
            batch,
            program,
            constants,
            comparisons,
            samples,
            margins,
            derivatives,
        }
    }

    /// Returns the expression of the trace.
    pub fn expr(&self) -> &'a Node {
        self.expr
    }

    /// Returns the batch of the trace.
    pub fn batch(&self) -> &'a Batch {
        self.batch
    }

    /// Returns the program of the expression.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Returns the number of samples.
    pub fn sample_count(&self) -> usize {
        self.samples.len()
    }

    /// Returns an iterator over the residual of each sample: the target
    /// minus the value of the expression. The residual is `None` if the
    /// batch has no targets or the expression has no real value for the
    /// sample.
    pub fn residuals(&self) -> impl ExactSizeIterator<Item = Option<F>> + '_ {
        self.samples.iter().map(|sample| sample.residual)
    }

    /// Returns the number of samples that have a residual.
    pub fn residual_count(&self) -> usize {
        self.residuals().flatten().count()
    }

    /// Returns the mean loss of the samples that have a residual, or
    /// `None` if no sample has a residual.
    pub fn mean_loss(&self, loss: Loss) -> Option<f64> {
        self.residuals()
            .flatten()
            .map(|residual| loss.value(residual.to_f64()))
            .collect::<Moments>()
            .mean()
    }

    /// Returns the exact value of each constant of the program, rounded
    /// to an `f64`. The evaluation rounds each value to the type `F`.
    pub(crate) fn constants(&self) -> &[f64] {
        &self.constants
    }

    /// Returns the identifier of each comparison, in pre-order.
    pub(crate) fn comparisons(&self) -> &[NodeId] {
        &self.comparisons
    }

    /// Returns an iterator over the results of each sample.
    pub(crate) fn rows(&self) -> impl Iterator<Item = Row<'_, F>> {
        let width = self.comparisons.len();
        self.samples
            .iter()
            .enumerate()
            .scan(0, move |start, (row, sample)| {
                let derivatives = &self.derivatives[*start..sample.derivatives_end];
                *start = sample.derivatives_end;
                Some(Row {
                    root: sample.root,
                    residual: sample.residual,
                    margins: &self.margins[row * width..(row + 1) * width],
                    derivatives,
                })
            })
    }
}

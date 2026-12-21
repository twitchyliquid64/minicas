# PLAN_STATS: per-node statistics for a batch evaluation

Status: phases 1 to 5 are implemented, and the facade and README part of
phase 6. The section "Not implemented" lists the rest.

## Goal

- Evaluate one expression against a batch of samples (variable values, and optionally a target value).
- Record statistics for each node of the AST: its values, its errors, and its effect on the error of the root.
- Use the statistics to fit constants (gradient methods) and to drive structural changes that a gradient cannot find.

## Design

### 1. Node identity (`minicas-core`, `ast/trace.rs`)

- `NodeId`: the pre-order index of a node, the same order as `Node::iter`. It indexes dense arrays.
- `NodeIndex`: built once per expression. It maps a `NodeId` to its `Path`, parent and children, and holds a hash of the expression.
- Statistics are valid for one expression. A rewrite makes them stale. `NodeIndex::describes` and `ExprStats::describes` detect this.

### 2. Trace (`minicas-core`, `ast/trace.rs`)

- `Node::trace(&ctx) -> Trace`: one evaluation that keeps an `Observation` for each node.
- `enum Observation { Value(TyValue), Error(EvalError), NotReached }`.
- An operation evaluates all of its operands, also after an error in the left operand. The error of the left operand has priority, so the root agrees with `finite_eval`.
- A piecewise function evaluates its conditions up to the first that is true or has an error, then only the selected branch. The other parts are `NotReached`.
- `±` gives `EvalError::Multiple` at its node. Its operands have values.
- The trace is exact. The statistics convert the values to `f64`.

### 3. Batch and reverse pass (`minicas-stats`)

- `Batch`: one column of `f64` for each variable, plus an optional target column. Values must be finite. Variables are rational only.
- `Loss`: `SquaredError` (half of the square of the residual) or `AbsoluteError`.
- The residual `r` is the target minus the root.
- Forward: trace each sample. Reverse: the root has the sensitivity 1, and each operand gets the sensitivity of its node times the local partial derivative.
- `abs`, `min`, `max` use a subgradient. A piecewise function passes the sensitivity to the selected branch only. A condition and its subexpressions have no sensitivity; a comparison records its margin (`lhs - rhs`).
- Each sample gives, per node: the value `v`, the sensitivity `s` (d root / d node), the gradient `g` (d loss / d node) and an estimate of the rounding error.

### 4. Statistics per node (`NodeStats`)

All accumulators are streaming and have `merge`, so batches can be split and combined (`ExprStats::merge`).

- Reach: samples, reached samples, errors that start at the node per `ErrorKind`, errors that come from an operand.
- Value distribution: `Moments` (mean, variance, skewness, kurtosis, minimum, maximum) and a `Histogram` with logarithmic bins for quantiles.
- Value classes: counts of zero, negative and integer values. Truth rate for boolean nodes. Margin moments for comparisons.
- `Distinct`: none, one exact value, or many. It keeps the exact rational value.
- Selection: the operand that `min`/`max` selects, and the branch that a piecewise function selects.
- Gradient: moments of `s` and of `g`, mean of `|g|`, mean of `g·v`, signal-to-noise ratio. The sum of `g²` is the diagonal of the Fisher matrix.
- Error coupling: covariance and correlation of `v` and `r`, and the mean residual per value bin.
- Local affine sums: `Σs²`, `Σs²v`, `Σs²v²`, `Σs·r`, `Σs·r·v` (see strategy A).
- Numerical health: the cancellation ratio `|a±b| / (|a|+|b|)` of sums and differences, and the relative rounding error estimate. The estimate adds one unit in the last place for each arithmetic operation and passes on the errors of the operands, scaled by the partial derivatives.
- `interval_range` gives the `eval_interval` range of an expression over the ranges of the batch columns.

### 5. Uses

Standard:

- `fit_constants`: Levenberg-Marquardt (default) or gradient descent. It builds the Jacobian from the sensitivities of the constants for each sample. A step is kept only if the loss decreases and no sample loses its value.
- `fittable_constants`: all rational constants, without exponents, root indices and constants in comparisons.

Based on the distributions:

- A. Local affine correction (`affine_corrections`). To first order, a change `Δ` at a node moves the root by `s·Δ`. Solve `Δ = a + b·v` by least squares from the five sums. The proposal wraps the node as `a + (1+b)·node`, or changes the constant. No extra evaluation is needed.
- B. Blame ranking (`rank_blame`). Rank nodes by the loss decrease that A predicts. This targets a mutation or replacement in a structure search.
- C. Residual by value bin (`residual_splits`). The value of a node where the mean residual changes sign. It is a place for a piecewise split or a non-linear term.
- D. Threshold tuning (`tune_thresholds`). A condition has no gradient. Try shifts of the right operand between the observed margins (at most 32 for one comparison) and measure the loss over the batch.
- E. Pruning (`prune`). One rational value for each sample: a constant. `min`/`max` with one operand always selected: that operand. A piecewise function loses the branches that no sample selects.
- F. Numerical health (`health`, `select_form`). Warnings for cancellation, rounding error and errors at their origin. `select_form` chooses the best of several equivalent forms; the caller produces the forms, for example with `minicas-crs`.
- G. Reparameterisation (`log_space_candidates`, `FitOptions::log_space`). A positive scale constant whose other operand is positive and covers a factor of 100 is fitted in log space.
- H. Resampling (`resample_weights`, `Batch::resample`). Weight the next batch toward samples with a large residual or a small margin. The draw is systematic and uses no random numbers.

The strategies return proposals (`Proposal { id, path, replacement, predicted_gain, kind }`). The caller applies a proposal with `Proposal::apply` and collects new statistics.

## Crate layout and API impact

- `minicas-core`: adds `Trace`, `Observation`, `NodeId`, `NodeIndex`, `Node::trace`. Additive, not a breaking change.
- `minicas-stats` (new, depends on `minicas-core` and `thiserror`): the rest.
- `minicas`: re-exports `minicas-stats` as `minicas::stats`.

## Decisions on the open questions

- The trace is exact and the statistics are `f64`. Speed is the cost: each sample is a rational evaluation.
- The statistics are in a new crate, not in `minicas-core`.
- Proposals are returned to the caller. No function applies them in a loop.

## Not implemented

- An `f64` evaluator for speed. Fitting evaluates the batch with rational numbers on each iteration.
- One trace per sign choice of `±`. An expression with `±` has an error for each sample.
- Boolean variables in a batch.
- Per-sample columns kept in the statistics. `fit_constants` runs its own pass for the Jacobian.
- Automatic verification of a `prune` proposal with `eval_interval`. `interval_range` is available to the caller.
- A per-operation condition number. The rounding error estimate replaces it, because it also accounts for the errors of the operands.
- A statistics report in `minicas-wasm` and the demo page.

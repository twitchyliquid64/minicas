# PLAN_STATS: per-node statistics for a batch evaluation

Status: phases 1 to 5 are implemented, and the facade and README part of
phase 6. The float evaluator of section 6 is implemented. The section "Not
implemented" lists the rest.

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
- An embedding evaluates only the entry that its selector selects. The other entries are `NotReached`.
- `±` gives `EvalError::Multiple` at its node. Its operands have values.
- The trace is exact. `minicas-stats` does not use it for a batch: it evaluates with floats (section 6), with the same rules. A test compares the float evaluation with the trace.

### 3. Batch and reverse pass (`minicas-stats`)

- `Batch`: one column for each variable, plus an optional target column. A rational variable has a column of finite `f64` values. A variable that selects the entry of an embedding has a column of variants of one enumeration type (`Batch::with_categories`). The batch has no boolean variables. A clone of a batch shares the values of each column and the targets, so `batch.clone().with_column(name, values)` gives a batch with one more column and copies no other column.
- `Loss`: `SquaredError` (half of the square of the residual) or `AbsoluteError`.
- The residual `r` is the target minus the root.
- Forward: evaluate each sample with `f64` floats (`Evaluator`, section 6). Reverse: the root has the sensitivity 1, and each operand gets the sensitivity of its node times the local partial derivative.
- `abs`, `min`, `max` use a subgradient. The derivative of `sin` is `cos`, and the derivative of `cos` is `-sin`. `rem(a, b)` has the derivative 1 for `a` and `-floor(a / b)` for `b`. A piecewise function passes the sensitivity to the selected branch only, and an embedding to the selected entry only. A condition and its subexpressions have no sensitivity; a comparison records its margin (`lhs - rhs`).
- Each sample gives, per node: the value `v`, the sensitivity `s` (d root / d node), the gradient `g` (d loss / d node) and an estimate of the rounding error.

### 4. Statistics per node (`NodeStats`)

All accumulators are streaming and have `merge`, so batches can be split and combined (`ExprStats::merge`).

- Reach: samples, reached samples, errors that start at the node per `ErrorKind`, errors that come from an operand.
- Value distribution: `Moments` (mean, variance, skewness, kurtosis, minimum, maximum) and a `Histogram` with logarithmic bins for quantiles.
- Value classes: counts of zero, negative and integer values. Truth rate for boolean nodes. Margin moments for comparisons.
- `Distinct`: none, one real value, or many. Two values are equal if their floats are equal.
- Selection: the operand that `min`/`max` selects, the branch that a piecewise function selects, and the entry that an embedding selects.
- Gradient: moments of `s` and of `g`, mean of `|g|`, mean of `g·v`, signal-to-noise ratio. The sum of `g²` is the diagonal of the Fisher matrix.
- Error coupling: covariance and correlation of `v` and `r`, and the mean residual per value bin.
- Local affine sums: `Σs²`, `Σs²v`, `Σs²v²`, `Σs·r`, `Σs·r·v` (see strategy A).
- Numerical health: the cancellation ratio `|a±b| / (|a|+|b|)` of sums and differences, and the relative rounding error estimate. The estimate adds one unit in the last place for each arithmetic operation and passes on the errors of the operands, scaled by the partial derivatives.
- `interval_range` gives the `eval_interval` range of an expression over the ranges of the batch columns.

### 5. Uses

Standard:

- `fit_constants`: Levenberg-Marquardt (default) or gradient descent. It builds the Jacobian from the sensitivities of the constants for each sample. A step is kept only if the loss decreases and no sample loses its value. It evaluates with the float evaluator of section 6. The loss is the squared error.
- `fittable_constants`: all rational constants, without exponents, root indices and constants in comparisons.
- `FitOptions::parameters` is `Parameters::Constants` (each fittable constant) or `Parameters::Only(Vec<Parameter>)`. A `Parameter` is an identifier and a `Scale` (`Linear` or `Log`). A parameter that is not a rational constant, a parameter that occurs two times, and a `Log` parameter that is not positive are errors.
- `BatchTrace<F>` is one evaluation of the batch with floats of the type `F`. `BatchTrace::collect` uses `f64`, and `BatchTrace::collect_as` uses the type that the caller selects. The trace keeps, for each sample, the value of the root, the residual, the margin of each comparison, and the derivative of the root with respect to each constant that the sample reaches. `fit_constants`, `redundant_directions`, `tune_thresholds` and `resample_weights` read the trace, so they share one evaluation. A function that evaluates the batch again uses the float type of the trace. The trace borrows the expression and the batch, and it is for the constants of the expression. The first evaluation of `fit_constants` comes from the trace, and each iteration evaluates the batch with new constants.
- `redundant_directions`: the changes of the parameters that change no value for any sample, to first order. It builds `J^T J` from the derivatives of the trace for the parameters of its options, with no evaluation. For such a direction `v`, `J v = 0`. The function scales each parameter to a diagonal of 1 in `J^T J` and returns the eigenvectors with an eigenvalue of at most `tolerance` times the largest eigenvalue (Jacobi method). It needs no list of patterns: it finds an embedding plus a constant, a sum of two embeddings and a product of two constants. A parameter with no effect on any sample is not a part of a direction.
- `FitOptions::gauge` is `Gauge::Free` (the default: the starting constants select one of the equal sets of constants) or `Gauge::MinimumNorm`. With `MinimumNorm`, the fit moves the converged constants along the redundant directions to the set with the smallest sum of the squares of the entries of embeddings. The combinations of directions that change no entry get the smallest sum of the squares of all parameters. For an embedding plus a constant, the entries get a mean of zero. Each move is followed by steps of the fit, because a direction can be redundant only to first order. A move is kept only if the loss does not increase by more than the rounding error and the constants become smaller. If not, the move is made shorter. `FitReport::redundant` lists the directions.
- The entries of an embedding are constants, so the fit learns one value for each variant. The row of the Jacobian for a sample holds only the parameters that the sample reaches. `FitReport::unidentified` lists the parameters with no effect on any sample, such as the entry for a variant that no sample has. The fit does not change them.

Based on the distributions:

- A. Local affine correction (`affine_corrections`). To first order, a change `Δ` at a node moves the root by `s·Δ`. Solve `Δ = a + b·v` by least squares from the five sums. The proposal wraps the node as `a + (1+b)·node`, or changes the constant. No extra evaluation is needed.
- B. Blame ranking (`rank_blame`). Rank nodes by the loss decrease that A predicts. This targets a mutation or replacement in a structure search.
- B2. Curvature blame (`curvature_blame`, `NodeStats::quadratic_fit`). Solve `Δ = a + b·v + c·v²` by least squares, and rank nodes by the gain that `c` adds to the gain of A. After a fit of the constants, the gain of A is zero at a node whose parent has an offset and a scale, such as `x` in `k·(x + k')·z`. The curvature gain is not zero there if the node has the wrong shape. The eight sums are sums of powers of `v − shift`, where the shift is the value of the first sample. The sums of the powers of `v` lose their digits for a value that is large or changes little. A merge moves the sums of one batch to the shift of the other. The fit moves the sums to the weighted mean of `v` and uses orthogonal regressors, so the gain of `c` is one term and is not a difference.
- C. Residual by value bin (`residual_splits`). The value of a node where the mean residual changes sign. It is a place for a piecewise split or a non-linear term.
- D. Threshold tuning (`tune_thresholds`). A condition has no gradient. Try each shift of the right operand between two observed margins. Two evaluations, with the comparison true and then false for all samples, give the loss of each sample on each side. Running sums over the samples sorted by margin give the loss of each shift, and a third evaluation measures the loss of the best shift. The margins and the loss with no shift come from the `BatchTrace`. A shift changes only a constant, so one program evaluates each shift of one comparison, and the comparisons with a constant as the right operand share one evaluator.
- E. Pruning (`prune`). One real value for each sample: a constant with the exact value of that float. With `ConstantForm::SimplestFraction` in `PruneOptions`, the constant is the first convergent of the continued fraction of the float that is equal to the float within the rounding error estimate of the node, if its denominator is not above a limit. So the float nearest to 1/3 becomes 1/3. The fraction is a guess; no exact evaluation confirms it. `min`/`max` with one operand always selected: that operand. A piecewise function loses the branches that no sample selects. An embedding gets no proposal, because its table keeps one entry for each variant.
- F. Numerical health (`health`, `select_form`). Warnings for cancellation, rounding error and errors at their origin. `FormScore::of` gives the score of a form from its statistics. `select_form` chooses the best of several equivalent forms; the caller produces the forms, for example with `minicas-crs`.
- G. Reparameterisation (`log_space_candidates`, `Parameters::with_log_scale`). A positive, fittable scale constant whose other operand is positive and covers a factor of 100 is fitted in log space.
- H. Resampling (`resample_weights`, `Batch::resample`). Weight the next batch toward samples with a large residual or a small margin. The residuals and the margins come from the `BatchTrace`. The draw is systematic and uses no random numbers.
- I. Dependence on a different quantity (`dependences`). For a target subexpression with the value `v` and the sensitivity `s`, and a regressor `u`, the function solves by least squares for the change `d` that makes `s * d` nearest to the residual:
  - `DependenceForm::Add`: `v` becomes `v + (a + b * u)`. For a constant, this is a constant that depends on `u`.
  - `DependenceForm::Replace`: `v` becomes `a + b * u`.
  - `DependenceForm::Entries`: `u` is a column of variants, and `v` gets one offset for each variant (an embedding).
  - `DependenceForm::Scale`: `u` is a column of variants, and `v` gets one factor for each variant: `v` becomes `v * e`. The change of the value is `v * d`, so the sums use `s * v` in the place of `s`. The baseline is one factor for all variants. `v` has a variable; for a subexpression with no variable, `Entries` is the same change. `Targets::Distinct` gives a score only to the highest product, quotient or negation of a chain, and gives none if a factor of the chain has no variable (`Entries` for that factor is the same change). A subexpression with a factor that is an embedding of the regressor gets no score.
  - `DependenceForm::SharedEntries`: `u` is a `Regressor::CategoryPair`, two columns of variants with one enumeration type. `v` becomes `v + (e1 + e2)`, one embedding for each column, and the two embeddings have the same entries. The change of the value for a sample is `t[g] + t[h]`, where `g` and `h` are the positions of its two variants. The sums are the sum of `s * s` for each pair of positions and the sum of `s * r` for each variant. The entries are the solution of the normal equations, with one unknown for each variant. The baseline is the best offset. The default regressors do not include a pair: the caller gives it. The expression has no relation between the two embeddings, so a fit changes their entries independently.
  - A `Regressor` is a column of the batch (real values or variants) or a subexpression. The default is each column of the batch.
  - The gain is a prediction to first order, and the dependence is linear in `u`. The caller applies the proposal, fits the constants and measures the loss.
  - The choice of the pairs has the larger effect on the cost and on the quality. `Targets::Distinct` gives no score to a target for which an added term has the same effect as for its parent (an operand of a sum, a difference or a negation, and the other operand of a product or a quotient with a subexpression that has no variable). A regressor that is the target gets no score. Each result has a `baseline_gain`: the gain of the same number of new constants with no regressor (an offset for `Add` and `Entries`, an offset and a scale of `v` for `Replace`). A result must have a gain above its baseline. `max_samples` (default 1024) limits the samples; the function uses samples at equal distances.
  - `BlockEvaluator::with_sensitivities` gives the column of derivatives of each requested node. One backward evaluation gives the sums for all pairs.
- K. Significance of the constants (`constant_significance`, `snap_constants`).
  - `constant_significance` reads a `BatchTrace` and uses the model of the Gauss-Newton method: the loss as a quadratic function of the parameters. From the matrix `J^T J` and the vector `J^T r`, it gives for each constant the value with the smallest loss (`estimate`), the standard error, the predicted increase of the loss for a given value if each other parameter changes (`predicted_increase`), and the distance of a value in standard errors (`z_score`). The matrix is scaled to a diagonal of 1 and gets a small ridge. A constant with a very large variance is not identified: it has no standard error, and a new value has no predicted cost.
  - `snap_constants` replaces a constant with a fraction with a small denominator. For each constant, the range of the values with a predicted loss in the limit gives the fraction (the first convergent of the continued fraction in the range). The function takes the constant with the smallest predicted increase, fits the other constants and measures the loss. It keeps the change if the measured loss is in the limit: the initial loss plus the fraction of `SnapLimit` and `max_increase`. The default, `SnapLimit::StandardErrors(2.0)`, is the fraction `4 / (n - k)` for `n` samples and `k` constants: the increase of the loss from a change of one constant by 2 standard errors. `SnapLimit::RelativeIncrease` is a fraction that does not depend on the batch. A constant with a new value does not change again. The structure of the expression does not change; the caller simplifies the result, for example `1 * x + 0`.
- J. Structure of an expression (`StructureKey`, `StructureSignature`), for a search that keeps different structures. They do not need a batch.
  - `StructureKey::of`: a 64-bit hash of the expression without the values of the fittable constants. The exponent of a power, the index of a root and each constant in a comparison keep their values. The order and the grouping of the operands of a sum, a product, a minimum or a maximum have no effect. The name of a variable is part of the structure. The key uses no algebra, so the caller folds and simplifies first.
  - `StructureSignature::of`: the key and the number of nodes of each subexpression. `similarity` is the weighted Jaccard index of two signatures, with the number of nodes as the weight. It is 1 for the same structure. One minus the similarity is a distance.

The strategies return proposals (`Proposal { path, replacement, kind }`). The caller applies a proposal with `Proposal::apply` and collects new statistics.

- A proposal names its subexpression by the path only. A path stays valid when a different subexpression is replaced. A `NodeId` does not.
- `ProposalKind` holds the effect on the loss: `AffineCorrection { predicted_gain }` (squared error, to first order), `Dependence { predicted_gain }` (squared error, to first order), `Threshold { gain }` (measured, for the given loss function), and three kinds that keep the value of the expression for each sample. `Proposal::gain` returns the gain or `None`.

### 6. Float evaluator (`Program`, `Evaluator`, `Float`)

The exact trace is too slow for a batch: each sample is an evaluation with rational numbers. Each evaluation of a batch uses floats. A loop that evaluates the batch many times changes only the constants, so the structure and the constants are separate:

- `Program`: the structure of an expression. It holds the `NodeIndex`, the operator of each node, the variables, the selectors of the embeddings with their enumeration types, and the identifiers of the rational constants. It does not hold the values of the constants. Two programs are equal if the structures are equal. `Program::describes` is the check for an expression.
- The constants are a slice of floats, one for each identifier in `Program::constant_ids`. `Program::constants` reads them from an expression, and `Program::with_constants` writes them to an expression.
- `Evaluator<F>`: built from a program and a batch. It converts the columns to `F` one time and finds the column of each variable one time. It holds the buffers for the values and the sensitivities, so the evaluation of a sample does not allocate.
- `Evaluator::forward(row, constants)` returns a `Forward`: the `NodeValue` of each node, the residual and the margin of a comparison. `Forward::backward` computes the sensitivities and returns a `Backward`. The sensitivities exist only in a `Backward`, so they cannot be read before they are computed.
- `Float`: a sealed trait for `f32` and `f64`. The sums of `fit_constants` are `f64` for each float type.
- The evaluator keeps the list of the nodes that the last sample reached. `forward` clears only those nodes, and `backward` visits only those nodes (`Backward::reached`). The cost of a sample depends on the nodes that it reaches, not on the size of the expression.
- An embedding selects its entry with one indexed lookup in a column of `u32` positions. The evaluator compares the enumeration type of the column with the type of the embedding one time, when it is built. In the reverse pass, the selected entry reads the sensitivity of its embedding, so the embedding does not search for the entry.
- The float evaluation has the rules of the trace: all operands are evaluated, the error of the left operand has priority, a piecewise function evaluates only the selected branch, and an embedding evaluates only the selected entry. It differs in the rounding, in the overflow of the float type and in `==`, which compares the rounded values.
- `ExprStats::collect` uses `Evaluator<f64>`: it needs the value and the sensitivity of each node that a sample reaches, which `Evaluator` gives. `Program::rounding` computes the estimate of the rounding error from the float values.

Measured for one fit of 5 constants over 2000 samples (release build, 11 to 12 iterations): 377 ms with the exact trace, 8 ms with the `f64` evaluator.

Measured for `ExprStats::collect` of a polynomial with 14 nodes over 10000 samples (release build): 92 ms with the exact trace, 8 ms with the `f64` evaluator. The construction of the batch needed 17 ms for the exact value of each sample, and needs 0.02 ms now.

Measured for one forward and one backward evaluation of one sample of `s[...] * x` (release build, `cargo run --release -p minicas-stats --example embed_cost`): 30 ns with 3 variants, 28 ns with 30 and 28 ns with 300. The piecewise function with the same values needs 54 ns, 259 ns and 2047 ns. A fit of the 300 entries over 20000 samples needs 116 ms. The solution of the linear system of the Levenberg-Marquardt method is dense, so it grows with the cube of the number of parameters.

Measured for one fit of an embedding plus a constant over 20000 samples (release build): 21 ms with `Gauge::Free` and 39 ms with `Gauge::MinimumNorm` for 3 variants, 28 ms and 69 ms for 100 variants, 132 ms and 1854 ms for 300 variants. The eigenvalue method for the redundant directions is dense, and it needs several passes over the matrix.

### 7. Block evaluator (`BlockEvaluator`)

`Evaluator` reads the operator of each node again for each sample. `BatchTrace::collect`, `fit_constants` and `tune_thresholds` evaluate each sample of the batch, so they use `BlockEvaluator`, which evaluates each node for a block of 512 samples:

- The operators of the program are the instructions. The evaluation of a block visits the nodes in reverse pre-order, reads the operator of a node one time, and computes the values of the block in a loop over slices. The compiler changes the loops of `+`, `-`, `*`, `/`, `min`, `max`, the comparisons and the selection of a piecewise function to vector instructions.
- The loops call the functions of `Evaluator` for the result and the partial derivatives of an operator (`arithmetic`, `compare`, `unary_partial`, `binary_partials`), each with a constant operator. So the two evaluators have one definition of each operator.
- A node has one of three buffers for a block: real values, boolean values, or a `NodeValue` for each sample. An operation on real values first computes all samples. If a result is not finite or has an error, it computes the block again with the function for one sample (`unary`, `binary`), which gives the kind of each error.
- A node with no variable of the batch in its subexpressions is uniform: it has one result for all samples. The evaluator computes the uniform nodes one time for each pass over the batch. Each rational constant is uniform, so a table of constants in an embedding has no cost for a block.
- The evaluator computes each node that is not uniform for each sample, also in a branch or an entry that a sample does not select. The results of the root, the margins and the derivatives are the results of `Evaluator`. A margin is `None` for a sample that does not reach its comparison; the evaluator finds those samples from the conditions and the selectors above the comparison.
- The backward pass visits the nodes in pre-order and writes one column of derivatives for each node that has a rational constant in its subexpressions. The derivative with respect to a constant in a uniform node is the derivative with respect to that node times the derivative of the node, which `Program::propagate` computes one time for each pass. An embedding gives the derivative of a sample to its selected entry only, so the cost of a sample does not depend on the number of uniform entries.
- A test compares the two evaluators for a list of expressions and for random expressions, with `f32` and `f64`.
- `BlockEvaluator` is public for a loop of a caller: `Program::block_evaluator`, `BlockEvaluator::run` and `Block`. `BlockEvaluator::set_column` replaces the values of one variable and keeps the plan and the buffers, for a caller that changes the values of a variable at each step. The plan changes only if the column gets or loses a value that is not finite.
- `BlockEvaluator::with_derivatives_for` gives the positions of the constants that need a derivative. The backward pass then does not visit a subexpression with no such constant, so the constant exponent of a power costs no logarithm. `fit_constants` gives its parameters. `Block::derivative_column` writes the derivative with respect to one constant for each sample of the block, for a caller that reads few constants and needs no list for each sample.

Measured with `cargo bench -p minicas-stats` for 10000 samples (release build, Apple silicon). The first time is for `Evaluator` and the second time is for `BlockEvaluator`:

| Benchmark | Per sample | In blocks |
| --- | --- | --- |
| `trace/f64/polynomial` | 1.32 ms | 0.21 ms |
| `trace/f64/rational` | 1.17 ms | 0.19 ms |
| `trace/f64/piecewise` | 0.71 ms | 0.21 ms |
| `trace/f64/guarded_division` | 0.89 ms | 0.24 ms |
| `trace/f64/embedding` | 0.44 ms | 0.09 ms |
| `fit/polynomial` | 43.3 ms | 9.0 ms |
| `fit/embedding` | 13.6 ms | 3.3 ms |
| `thresholds/piecewise` | 28.8 ms | 3.4 ms |

The time of `thresholds/piecewise` also has the effect of an accumulator for the mean loss that does not compute the higher moments.

One forward evaluation of the polynomial needs 3 ns for each sample, and one forward and one backward evaluation need 8 ns. The other time of a trace is the list of the derivatives of each sample, and the other time of a fit is the sums of `J^T J`.

## Crate layout and API impact

- `minicas-core`: adds `Trace`, `Observation`, `NodeId`, `NodeIndex`, `Node::trace`. Additive, not a breaking change.
- `minicas-stats` (new, depends on `minicas-core` and `thiserror`): the rest.
- `minicas`: re-exports `minicas-stats` as `minicas::stats`.

## Decisions on the open questions

- Each evaluation of a batch uses floats. The first version of `ExprStats::collect` used the exact trace; it was removed for speed. The results that change: `Distinct` compares floats, `prune` gives a constant the exact value of a float (`x / (3 * x)` becomes the float nearest to 1/3, not 1/3), and `==` compares rounded values. `Batch` does not keep an exact value for each sample.
- `ExprStats` does not own its expression. The statistics depend on the constants, so the check for stale statistics compares the constants too. A `Program` does not depend on the constants.
- The float type is a type parameter of the evaluator, not of the whole crate. The statistics and the sums of the fit are `f64`.
- The statistics are in a new crate, not in `minicas-core`.
- Proposals are returned to the caller. No function applies them in a loop.

## Not implemented

- A machine-code compiler for a program. The block evaluator has no interpreter cost for each sample, and the output for each sample has the larger part of the time that remains.
- Statistics from the block evaluator. `ExprStats::collect` evaluates one sample at a time with `Evaluator`, and the sums of each node for each sample have the larger part of its time.
- A loss function other than the squared error in `fit_constants`, `rank_blame`, `affine_corrections` and `residual_splits`. `Loss::AbsoluteError` changes the gradient statistics and the loss of `tune_thresholds` only.
- One trace per sign choice of `±`. An expression with `±` has an error for each sample.
- Boolean variables in a batch.
- For `snap_constants`: new values for the exponent of a power or the constant of a comparison.
- A similarity of two expressions from their residuals, and a selection of different candidates for a beam.
- For `dependences`: a choice of the targets from the gradient statistics, regressors that are not in the batch or in the expression (a product of two columns, a power of a column), a dependence that is not linear in the regressor (a binned mean of the residual against the regressor shows its shape), and a measured gain after a fit of the constants.
- A sparse solution of the linear system of the Levenberg-Marquardt method. The entries of one embedding do not interact, but the solution treats the matrix as dense. The search for the redundant directions also treats the matrix as dense.
- A move along a direction that is almost redundant. `redundant_directions` reports such a direction if the tolerance is larger, with its curvature.
- A warning for a redundant direction in `health`. `health` reads `ExprStats`, which has no cross terms between the parameters.
- An embedding with a vector value. An embedding of dimension d is d embeddings with the same selector.
- Per-sample columns kept in the statistics. `ExprStats` keeps sums only. `BatchTrace` keeps the results of each sample for the float evaluation.
- Automatic verification of a `prune` proposal with `eval_interval`. `interval_range` is available to the caller.
- A per-operation condition number. The rounding error estimate replaces it, because it also accounts for the errors of the operands.
- A statistics report in `minicas-wasm` and the demo page.

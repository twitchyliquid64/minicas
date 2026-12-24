# minicas

A small computer algebra system (CAS) in Rust.

- `minicas-core` (`crates/minicas-core`): the expression AST, parsing,
  evaluation (finite and interval), type checking, constant folding,
  rearrangement, predicates and the rule engine.
- `minicas-crs` (`crates/minicas-crs`): the rewrite rules for simplification
  and factorisation. The rules are TOML files in `crates/minicas-crs/rules/`.
  `build.rs` validates them and embeds them in the crate. Each rule has a
  `tests` list of `{from, to}` pairs. `benches/simplify.rs` measures
  `simplify_with`.
- `minicas-stats` (`crates/minicas-stats`): statistics for each node of an
  expression over a batch of samples (`ExprStats`), and the algorithms that
  use them: constant fitting, proposals for structural changes and numerical
  checks. It also has the float evaluator (`Program`, `Evaluator`) for a
  loop that changes only the constants. `BlockEvaluator` evaluates
  blocks of samples for the trace, the fit, the search for thresholds and
  a loop of a caller. `benches/eval.rs` measures them. If you
  change an operator, the test in `block.rs` compares the two evaluators.
  `PLAN_STATS.md` describes the design.
- `minicas` (`crates/minicas`): the user-facing crate. It re-exports the other
  three crates.
- `minicas-wasm` (`crates/wasm`): the crates compiled to one WebAssembly
  module, with no `wasm-bindgen`. `js/minicas.js` wraps the module, and
  `demo/index.html` is a demo page. `build.sh` builds the module into `js/`.
  Reports pass to JavaScript as JSON. If you change a report, change
  `js/minicas.d.ts` and the demo page too.

The first four crates are published on crates.io. `minicas-wasm` is not.

## Comments and documentation

All code comments (`//`), doc comments (`///`, `//!`) and other prose in the
code must be written in simple technical English, in the style of ASD-STE100
(Simplified Technical English).

- Use short, declarative sentences. One idea per sentence. Put the subject
  first and the verb next.
- Use the active voice and the present tense.
- Use the standard technical term (expression, subexpression, coefficient,
  constant folding, associative and commutative, piecewise function,
  interval). Use the same word for the same thing every time. Do not use a
  word as a different part of speech for effect.
- Say directly what the code does and why. Do not make the reader decode the
  sentence.
- Doc comments start with what the item is or does ("Returns ...", "The
  operator of ..."). List failure cases under an `# Errors` heading.
- A comment must agree with the code. If you change the code, change the
  comment.

The following are not allowed:

- Mannered or literary prose: inverted word order, elliptical sentences with
  no verb, riddles, wordplay, rhetorical questions, metaphors and
  personification ("the node wants", "the rule knows").
- "Neuralese": compressed, idiosyncratic phrasing that only makes sense to
  its writer, private shorthand, or invented names for things that have a
  standard name.
- Filler and narration ("Note that", "Here we", "Now", "Simply").

Example:

```rust
// Bad:  Two minuses, no minus.
// Good: A negation of a negation is the original expression.

// Bad:  Constants go left, the rest goes right.
// Good: Move the constant to the left operand of a multiplication.
```

## Development conventions and hard rules

- Use **Conventional Commits** for the commit message. Prefer one commit
  per unit of work or large step, not one commit for a whole session.
- Commit and push on `main` (no branches or PRs). Push at the end of a
  session or when asked.
- Before each commit, run `cargo fmt --all`, then
  `cargo clippy --workspace --all-targets -- -D warnings`, then
  `cargo test --workspace`.
- Justify any `#[allow(...)]` with a comment.
- The crates are published, so a change to a public item is a breaking
  change. Say so in the commit message (`feat!:` or a `BREAKING CHANGE:`
  footer).

### Rust coding standards

#### Functional over imperative

- Iterator chains over manual loops. Use `map`, `filter`, `collect`,
  `try_fold`, `flat_map` instead of `for` with mutable accumulators. Use
  `for` only when side effects dominate or control flow makes a chain
  awkward.
- Combinators on `Option`/`Result`: `map`, `and_then`, `ok_or`,
  `unwrap_or_else`, `map_err`, not a `match` that rebuilds the same enum.
- Immutable by default. Use `mut` only when required. If you build a `Vec`
  with `push`, try `.collect()`.
- No index-based iteration. Use `.iter()`, `.enumerate()`, `.zip()`,
  `.windows()`, `.chunks()` instead of `for i in 0..xs.len()`.

#### Idiomaticity

- Use the cheapest reference that works: `&str` over `&String`, `&[T]` over
  `&Vec<T>`, `&Path` over `&PathBuf`, `impl AsRef<Path>` at boundaries.
- `impl IntoIterator<Item = T>` to consume a sequence; `impl Iterator<Item =
  T>` to return one (avoid allocating).
- Make illegal states unrepresentable. Encode invariants in the type system:
  enums for mutually exclusive states (not bool flags plus `Option`s),
  non-empty collections as `(T, Vec<T>)`, parsed types instead of
  strings that were validated and then passed on. If a function cannot be
  called in some state, that state must not typecheck.
- Newtypes for domain values over bare primitives. Write them by hand. Keep
  the field `pub(crate)` if only the crate may construct a value (see
  `Const`).
- Implement `Default` only when the default is meaningful.
- For a type with many fields or optional settings, use a builder or an
  options struct with a meaningful `Default`. Do not add `bool` parameters
  to select a behaviour; use an enum.
- Cloning discipline: `.clone()` is fine for `Arc`/`Rc` and small Copy-like
  types. If you clone a `String`/`Vec`/`HashMap` to satisfy the borrow
  checker, restructure or borrow instead.
- Captured-identifier formatting: `format!("{path}")` over
  `format!("{}", path)`.
- `Display` is for users and `Debug` is for developers. Do not use one for
  the other.

#### Error handling

- Create an enum type for errors, either crate-wide or for specific
  operations where a distinct error makes sense (see `EvalError`,
  `TypeError`, `RaiseError`). Do not return `Result<_, ()>`.
- Use `Option` for simple cases, such as getters where the value does not
  apply to a valid case or variant.
- `unwrap()`/`panic!` only for broken invariants. Use `unwrap()` in tests
  and doc examples only; in production code use
  `expect("why the invariant holds")`. Never use them for recoverable
  conditions.
- Never swallow errors. No `let _ = result;` or `.ok()` discard without a
  comment that justifies it.
- Preserve the source chain. Wrap errors, do not replace them, so they trace
  back through `source()`.
- Validate at the boundary and trust the data inside.

#### Other

- `unsafe` requires a `// SAFETY:` comment that covers every caller
  invariant.
- Testing: test behaviour, not implementation; one concept per test;
  integration tests under `tests/` for cross-crate flows. A new rewrite rule
  needs `tests` entries in its TOML file. Public items need a doc example
  that runs as a doctest. The examples in `README.md` also run as doctests
  (`ReadmeDoctests` in `crates/minicas/src/lib.rs`), so keep them correct.
- Dependencies: prefer std, then crates already in the workspace, then crates
  listed on <https://blessed.rs>. Pin versions in the workspace
  `Cargo.toml`; crate-level `Cargo.toml` files inherit with
  `workspace = true` and never specify their own version.

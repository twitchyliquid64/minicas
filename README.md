# minicas

[![Crates.io](https://img.shields.io/crates/v/minicas.svg)](https://crates.io/crates/minicas) [![docs.rs](https://docs.rs/minicas/badge.svg)](https://docs.rs/minicas)

A small computer algebra system (CAS) in Rust. It parses, evaluates,
simplifies and rearranges algebraic expressions. Values are exact rational
numbers or booleans.

## Crates

| Crate | Role |
|-------|------|
| `minicas` (`crates/minicas`) | The user-facing crate. It re-exports `minicas-core` as `minicas::core`, `minicas-crs` as `minicas::rules` and `minicas-stats` as `minicas::stats`, with a `prelude` and an `algs` module. |
| `minicas-core` (`crates/minicas-core`) | The expression AST: parsing, evaluation with values and with intervals, type checking, constant folding, rearrangement, predicates and the rule engine. |
| `minicas-crs` (`crates/minicas-crs`) | The rewrite rules for simplification and factorisation, as TOML files. |
| `minicas-stats` (`crates/minicas-stats`) | Statistics for each node of an expression over a batch of samples, and the algorithms that use them: constant fitting, error attribution, threshold tuning and pruning. |
| `minicas-wasm` (`crates/wasm`) | Not published. minicas compiled to WebAssembly, with a JavaScript wrapper (`js/minicas.js`) and a demo page (`demo/`). |

The crate docs ([docs.rs](https://docs.rs/minicas)) describe each crate in full.

To try minicas in a browser, build the WebAssembly module and serve the
demo page:

```sh
rustup target add wasm32-unknown-unknown   # once
crates/wasm/build.sh
python3 -m http.server --directory crates/wasm 8000
# open http://localhost:8000/demo/
```

## Examples

### Parse and evaluate

Parse an expression from a string. The name of a variable is a letter or
`_`, then letters, digits and `_`, for example `flow_rate2`. A number before
a variable is a coefficient, so `2y` is `2 * y`. A piecewise expression has
the form `{a if condition; otherwise b}`.

```rust
use minicas::prelude::*;

let n: Node = "{x if x > y; otherwise y}".parse().unwrap();
assert_eq!(n.finite_eval(&[("x", 42.into()), ("y", 4.into())]), Ok(42.into()));
```

The values of the variables can be in a slice, an array, a `Vec` or a map.

`rem(a, b)` is the remainder of the floored division of `a` by `b`:
`a - b * floor(a / b)`. The remainder is exact. It is zero or has the sign
of `b`, so `rem(-1, 3)` is 2.

`sin(a)` and `cos(a)` are the sine and the cosine of an operand in radians.
Their values are not exact: a value is the nearest `f64` value, as a
rational number. A root that is not rational has such a value too.

```rust
use minicas::prelude::*;

let n: Node = "2 * sin(x) + cos(0)".parse().unwrap();
let value = n.finite_eval(&[("x", 1.into())]).unwrap().to_f64().unwrap();
assert!((value - (2.0 * 1f64.sin() + 1.0)).abs() < 1e-12);
```

### Embeddings

An embedding is a table with one entry for each variant of an enumeration.
A variable selects the entry. The text form is `a[Yes: 2x, No: 1]`: the
variable `a` has the enumeration type with the variants `Yes` and `No`. The
table always has one entry for each variant. An entry is an expression.

```rust
use minicas::core::EnumTy;
use minicas::prelude::*;

let n: Node = "a[Yes: 2x, No: 1, Maybe: 0] + 1".parse().unwrap();
let answer = EnumTy::new(["Yes", "No", "Maybe"]).unwrap();
let yes = TyValue::from(answer.variant("Yes").unwrap());
assert_eq!(n.finite_eval(&[("a", yes), ("x", 4.into())]), Ok(9.into()));
```

The evaluation selects the entry with one indexed lookup and evaluates only
that entry. `fit_constants` learns the entries, see "Statistics over a
batch".

### Build an expression

`Node::var` and `Node::constant` make the leaves of an expression. The
arithmetic operators join expressions, and also accept an `i32` as either
operand:

```rust
use minicas::prelude::*;

let x = Node::var("x");
let n = 3 * (x.clone() + 1) - x;
assert_eq!(n, "3 * (x + 1) - x".parse().unwrap());
assert_eq!(n.to_string(), "3 * (x + 1) - x");
```

Evaluate an expression over intervals. Each variable has a lower bound and
an upper bound. The result is a list of intervals. Together they contain
every value of the expression:

```rust
use minicas::prelude::*;

let n: Node = "x - 2y".parse().unwrap();
let intervals = n
    .eval_interval(&[("x", (1.into(), 2.into())), ("y", (5.into(), 6.into()))])
    .unwrap()
    .collect::<Result<Vec<_>, _>>();
assert_eq!(intervals, Ok(vec![((-11).into(), (-8).into())]));
```

### Simplify

`simplify` applies the rewrite rules of `minicas-crs` and combines like
terms until the expression does not change. Like terms combine in any
position of a sum, and like factors combine in any position of a product.
`simplify_with` takes a `RuleSet`. `RuleSet::All` also applies the
factorisation rules:

```rust
use minicas::prelude::*;

let mut n = Node::try_from("5x * 2x").unwrap();
simplify_with(&mut n, RuleSet::All).unwrap();
assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());

let mut n = Node::try_from("(a - a) / b").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("0").unwrap());

let mut n = Node::try_from("x + 3x - 2 + 5").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("4x + 3").unwrap());

let mut n = Node::try_from("pow(2x, 3) / x").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("8 * pow(x, 2)").unwrap());

let mut n = Node::try_from("{1 if x < x; otherwise sqrt(pow(y, 2))}").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("|y|").unwrap());

let mut n = Node::try_from("x * y + z - y * x * 3").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("z - 2 * x * y").unwrap());

let mut n = Node::try_from("(6 * x * y) / (4 * x)").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("(3y) / 2").unwrap());
```

`simplify_with` also takes `SimplifyOptions`. The options can disable rules
by name. The combination of like terms still applies, so it removes a
factor of 1 or a term of 0 also when the rules for them are disabled. The
options also select the form of a fractional coefficient. By default a
coefficient splits into an integer numerator and an integer denominator, so
`1/2 * x` becomes `x / 2`. `Coefficients::Whole` keeps the coefficient as one
constant in front of the product. This is useful when the constants are
parameters to fit:

```rust
use minicas::prelude::*;
use minicas::algs::{Coefficients, SimplifyOptions};

let mut n = Node::try_from("pow(x, 1)").unwrap();
simplify_with(&mut n, RuleSet::Default.without(["elim-pow-1"]).unwrap()).unwrap();
assert_eq!(n, Node::try_from("pow(x, 1)").unwrap());

let options = SimplifyOptions::default().coefficients(Coefficients::Whole);
let mut n = Node::try_from("x / 4 + x / 4").unwrap();
simplify_with(&mut n, options).unwrap();
let half = Node::constant(Node::try_from("1 / 2").unwrap().finite_eval(&()).unwrap());
assert_eq!(n, half * Node::var("x"));
```

`simplify` multiplies out the products of a sum if terms then cancel. This
step is slow in comparison with the other steps, and it changes few
expressions. `Cancellation::Skip` removes the step, for a caller that
simplifies many expressions. It works with each rule set and each form of
the coefficients:

```rust
use minicas::prelude::*;
use minicas::algs::{Cancellation, Coefficients, SimplifyOptions};

let options = SimplifyOptions::default()
    .coefficients(Coefficients::Whole)
    .cancellation(Cancellation::Skip);
let mut n = Node::try_from("(x + 1) * (x - 1) - pow(x, 2) + 1").unwrap();
simplify_with(&mut n, options).unwrap();
assert_ne!(n, Node::constant(0));

simplify(&mut n).unwrap();
assert_eq!(n, Node::constant(0));
```

`collect_like_terms` in `minicas::core::ast` does only the combination of like
terms and like factors. `collect_like_terms_with` also takes the form of the
coefficients.

### Expand

`expand` multiplies out each product of sums and each power of a sum, then
simplifies the result. `simplify` multiplies out the products of a sum only
if terms of the sum then cancel, so it never makes an expression larger:

```rust
use minicas::prelude::*;

let mut n = Node::try_from("(x + 1) * (x - 1)").unwrap();
expand(&mut n).unwrap();
assert_eq!(n, Node::try_from("pow(x, 2) - 1").unwrap());

let mut n = Node::try_from("pow(a + b, 2)").unwrap();
expand(&mut n).unwrap();
assert_eq!(n, Node::try_from("pow(a, 2) + 2 * a * b + pow(b, 2)").unwrap());

// No terms cancel, so `simplify` keeps the product.
let mut n = Node::try_from("(x + 1) * (x - 1)").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("(x + 1) * (x - 1)").unwrap());

// Terms cancel.
let mut n = Node::try_from("(x + 1) * (x - 1) - pow(x, 2) + 1").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::try_from("0").unwrap());

// The two sides are the same polynomial.
let mut n = Node::try_from("pow(x + 1, 2) == pow(x, 2) + 2x + 1").unwrap();
simplify(&mut n).unwrap();
assert_eq!(n, Node::constant(true));
```

The expansion does not change a denominator, a power with an exponent that
is not a constant integer from 2 to 4, or a product with more than 256
terms. `expand` in `minicas::core::ast` takes these limits as an
`ExpandLimits` and does only the expansion.

### Constant folding

`fold` evaluates the subexpressions that contain no variables:

```rust
use minicas::prelude::*;
use minicas::algs::fold;

let mut n = Node::try_from("x + (3 * --2)").unwrap();
fold(&mut n).unwrap();
assert_eq!(n, Node::try_from("x + 6").unwrap());
```

### Rearrange

`make_subject` rearranges the equation `lhs = rhs` for a variable. The
result replaces `lhs`. This example rearranges `y = 3x + 2` for `x`:

```rust
use minicas::prelude::*;
use minicas::algs::make_subject;

let mut lhs = Node::var("y");
make_subject(&mut lhs, &"3x + 2".parse().unwrap(), &Node::var("x")).unwrap();
assert_eq!(lhs, "(y - 2) / 3".parse().unwrap());
```

When the rearrangement has more than one solution, the result uses `±`:

```rust
use minicas::prelude::*;
use minicas::algs::make_subject;

// The distance between two points, rearranged for x2.
let mut lhs = Node::var("d");
make_subject(
    &mut lhs,
    &"sqrt(pow(x2 - x1, 2) + pow(y2 - y1, 2))".parse().unwrap(),
    &Node::var("x2"),
)
.unwrap();
assert_eq!(lhs, "0 ± sqrt(pow(d, 2) - pow(y2 - y1, 2)) + x1".parse().unwrap());
```

### Statistics over a batch

`ExprStats::collect` evaluates an expression for each sample of a batch. It
records statistics for each node: the distribution of the values, the
errors, the selected branches and the gradient of the loss against the
targets. The functions of `minicas::stats` use the statistics to change the
expression. `PLAN_STATS.md` describes the design.

Each evaluation of a batch uses floats. `ExprStats::collect` evaluates
with `f64`. `fit_constants`, `tune_thresholds`, `resample_weights` and
`redundant_directions` each read a `BatchTrace`: one evaluation of the
batch, which the functions share. `BatchTrace::collect` evaluates with `f64`, and
`BatchTrace::collect_as` with `f64` or `f32`.

`fit_constants` and `tune_thresholds` also evaluate the batch many times
with different constants. A
`Program` holds the structure of an expression without the values of its
constants, and its `Evaluator` evaluates each sample with `f64` or `f32`
floats. Use these types for a loop of your own that changes only the
constants.
A `BlockEvaluator` evaluates the same program for blocks of samples. It
is faster for a loop that evaluates each sample of the batch, and
`BlockEvaluator::set_column` replaces the values of a variable between two
evaluations.

```rust
use minicas::prelude::*;
use minicas::stats::{
    Batch, BatchTrace, ExprStats, FitOptions, Loss, PruneOptions, fit_constants, prune,
    resample_weights,
    tune_thresholds,
};

// The target is 3x - 1 below 1.5, and x / 2 + 4 from 1.5.
let xs: Vec<f64> = (-8..=12).map(|i| f64::from(i) * 0.5).collect();
let targets = xs.iter().map(|x| if *x < 1.5 { 3.0 * x - 1.0 } else { 0.5 * x + 4.0 }).collect();
let batch = Batch::new([("x", xs)]).unwrap().with_targets(targets).unwrap();

let n: Node = "{0 if x > 1000; 1 * x + 0 if x < 0; otherwise 1 * x + 0}".parse().unwrap();
let stats = ExprStats::collect(&n, &batch, Loss::SquaredError);

// No sample selects the first branch.
assert_eq!(stats.node(stats.index().root()).unwrap().selection(), &[0, 8, 13]);
let n = prune(&n, &stats, &PruneOptions::default()).unwrap()[0].apply(&n).unwrap();
assert_eq!(n, "{1 * x + 0 if x < 0; otherwise 1 * x + 0}".parse().unwrap());

// Fit the constants with the gradients.
let fitted = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
assert!(fitted.final_loss < fitted.initial_loss);

// A comparison has no gradient. Move the threshold with a search over the
// batch, and fit the constants again. The weights for the next batch come
// from the same trace.
let n = fitted.expr;
let trace = BatchTrace::collect(&n, &batch);
assert_eq!(resample_weights(&trace, 1.0).len(), 21);
let n = tune_thresholds(&trace, Loss::SquaredError).unwrap()[0].apply(&n).unwrap();
let refitted = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
assert!(refitted.final_loss < fitted.final_loss);
```

The entries of an embedding are constants, so `fit_constants` learns one
value for each variant. The batch has a column of variants for the
selector:

```rust
use minicas::core::EnumTy;
use minicas::prelude::*;
use minicas::stats::{BatchTrace, Batch, FitOptions, fit_constants};

let n: Node = "a[Yes: 0, No: 0] * x".parse().unwrap();
let answer = EnumTy::new(["Yes", "No"]).unwrap();
let (yes, no) = (answer.variant("Yes").unwrap(), answer.variant("No").unwrap());
let batch = Batch::new([("x", vec![1.0, 2.0, 3.0, 4.0])])
    .unwrap()
    .with_categories("a", answer.clone(), [yes.clone(), no.clone(), yes, no])
    .unwrap()
    .with_targets(vec![2.0, 6.0, 6.0, 12.0])
    .unwrap();
let fitted = fit_constants(&BatchTrace::collect(&n, &batch), &FitOptions::default()).unwrap();
assert_eq!(fitted.expr, "a[Yes: 2, No: 3] * x".parse().unwrap());
```

Some expressions have more than one set of constants with the same values.
In `a[Yes: 1, No: 2] + 10`, an increase of each entry and the same decrease
of the constant change no value. `redundant_directions` returns these
changes for the trace of an expression and a batch. With `Gauge::MinimumNorm`,
`fit_constants` returns one set that does not depend on the starting
constants: the entries of an embedding plus a constant have a mean of zero.

```rust
use minicas::core::EnumTy;
use minicas::prelude::*;
use minicas::stats::{BatchTrace, Batch, FitOptions, Gauge, Program, fit_constants};

let n: Node = "a[Yes: 0, No: 0] + 0".parse().unwrap();
let answer = EnumTy::new(["Yes", "No"]).unwrap();
let batch = Batch::new([("x", vec![0.0, 0.0])])
    .unwrap()
    .with_categories("a", answer.clone(), answer.variants())
    .unwrap()
    .with_targets(vec![11.0, 12.0])
    .unwrap();
let options = FitOptions { gauge: Gauge::MinimumNorm, ..FitOptions::default() };
let fitted = fit_constants(&BatchTrace::collect(&n, &batch), &options).unwrap();
// The fitted constants are floats: the entries -0.5 and 0.5, and 11.5.
let constants: Vec<f64> = Program::new(&fitted.expr).constants(&fitted.expr).unwrap();
let expected = [-0.5, 0.5, 11.5];
assert!(constants.iter().zip(expected).all(|(c, e)| (c - e).abs() < 1e-9));
assert_eq!(fitted.redundant.len(), 1);
```

## Rewrite rules

The rules are TOML files in `crates/minicas-crs/rules/`, one file for each
class of rule: identities, negation, like terms, factoring, powers, roots,
fractions, absolute values, remainders, the sine and the cosine, minimum and
maximum,
comparisons and piecewise functions. The build script of `minicas-crs` validates each file and embeds
it in the crate. Each rule has:

- `match`: the predicate that selects the node. `match.op` is the operator.
  `op = 'cmp'` matches each comparison operator.
  `match.lhs` and `match.rhs` are predicates on the operands. `is` matches
  an expression with no variables whose value is in a class: `integer`,
  `even`, `odd`, `positive`, `negative`, `nonnegative`, `nonzero`, `number`
  or `true`. The classes `positive`, `negative`, `nonnegative` and `nonzero`
  also match an expression with variables, if its structure shows that each
  of its values is in the class: `|x| + 1` is positive. A list of classes,
  such as `is = ['integer', 'positive']`, needs each class.
  `match.equal` lists pairs of paths to subexpressions that must be equal.
  The order of the operands of a commutative operator is not important, so
  `a + b` is equal to `b + a`.
  `not` holds a predicate that the node must not match.
  `match.where` lists conditions on constant expressions. A condition copies
  subexpressions of the node into the template `expr` and needs the value of
  the result to be in the classes `is`. For example, `{expr = '1 / 1',
  replace = [[[0, 1], [0]], [[1], [1]]], is = 'integer'}` needs the
  subexpression at `[0, 1]` to be a multiple of the subexpression at `[1]`.
- An action: `replace` (copy one node over another), `swap` (exchange two
  nodes), `set` (write a fixed expression over a node) or `rewrite` (build a
  new node from a template). Each node is given by its path from the matched
  node, as a list of operand indices.
- `meta`: `is_simplify = true` puts the rule in `RuleSet::Default`.
  `alt_form = true` marks an equivalent form that is not simpler. No
  rule set applies an alternative form.
  `commutative = true` also matches the node with its two operands in the
  other order. The operator must be `+`, `*`, `min` or `max`.
- `tests`: pairs of `{from, to}` expressions. The build script makes one
  test for each rule, and the test checks each pair.
- `no_match`: expressions that the predicate must not match. The test of the
  rule checks each expression.

A rule matches a fixed shape of two operands. `simplify` also runs
algorithms that work on a sum, a product or a piecewise function of any
shape: `collect_like_terms` combines like terms and like factors,
`prune_piecewise` removes the arms of a piecewise function that do not
change its value, `cancel_by_expansion` multiplies out the products of a
sum if terms then cancel, and, for `RuleSet::All`, `factor_common_factors`
writes the common factors of the terms of a sum as factors of a product.

A rule does not apply if its result has more `±` operators than the
expression. Each `±` chooses its sign independently, so two copies of an
operand that contains `±` have values that one copy does not have.

A further test evaluates both expressions of each `{from, to}` pair at many
values of the variables, and requires the same values wherever `from` has a
value. A test of random expressions also checks that `simplify` keeps the
values of each expression.

```toml
[elim-negation-of-negation]
meta = {is_simplify = true}
match.op = 'neg'
match.lhs = {op = 'neg'}
replace.from = [0, 0]
replace.to = []
tests = [
	{from = '--a', to = 'a'},
]
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT), at your option.

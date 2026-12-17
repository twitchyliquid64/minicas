# minicas

[![Crates.io](https://img.shields.io/crates/v/minicas.svg)](https://crates.io/crates/minicas) [![docs.rs](https://docs.rs/minicas/badge.svg)](https://docs.rs/minicas)

A small computer algebra system (CAS) in Rust. It parses, evaluates,
simplifies and rearranges algebraic expressions. Values are exact rational
numbers or booleans.

## Crates

| Crate | Role |
|-------|------|
| `minicas` (`crates/minicas`) | The user-facing crate. It re-exports the other two crates, with a `prelude` and an `algs` module. |
| `minicas-core` (`crates/minicas-core`) | The expression AST: parsing, evaluation with values and with intervals, type checking, constant folding, rearrangement, predicates and the rule engine. |
| `minicas-crs` (`crates/minicas-crs`) | The rewrite rules for simplification and factorisation, as TOML files. |

The crate docs ([docs.rs](https://docs.rs/minicas)) describe each crate in full.

## Examples

### Parse and evaluate

Parse an expression from a string. A number before a variable is a
coefficient, so `2y` is `2 * y`. A piecewise expression has the form
`{a if condition; otherwise b}`.

```rust
use minicas::prelude::*;

let n = Node::try_from("{x if x > y; otherwise y}").unwrap();
assert_eq!(
    n.finite_eval(&vec![("x", 42.into()), ("y", 4.into())]),
    Ok(42.into()),
);
```

Evaluate an expression over intervals. Each variable has a lower bound and
an upper bound. The result is a list of intervals. Together they contain
every value of the expression:

```rust
use minicas::prelude::*;

let n = Node::try_from("x - 2y").unwrap();
let intervals = n
    .eval_interval(&vec![
        ("x", (1.into(), 2.into())),
        ("y", (5.into(), 6.into())),
    ])
    .unwrap()
    .collect::<Result<Vec<_>, _>>();
assert_eq!(intervals, Ok(vec![((-11).into(), (-8).into())]));
```

### Simplify

`simplify` applies the rewrite rules of `minicas-crs` and combines like
terms until the expression does not change. Like terms combine in any
position of a sum, and like factors combine in any position of a product.
The second argument also enables the factorisation rules:

```rust
use minicas::prelude::*;

let mut n = Node::try_from("5x * 2x").unwrap();
simplify(&mut n, true).unwrap();
assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());

let mut n = Node::try_from("(a - a) / b").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("0").unwrap());

let mut n = Node::try_from("x + 3x - 2 + 5").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("4x + 3").unwrap());

let mut n = Node::try_from("pow(2x, 3) / x").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("8 * pow(x, 2)").unwrap());

let mut n = Node::try_from("{1 if x < x; otherwise sqrt(pow(y, 2))}").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("|y|").unwrap());

let mut n = Node::try_from("x * y + z - y * x * 3").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("z - 2 * x * y").unwrap());

let mut n = Node::try_from("(6 * x * y) / (4 * x)").unwrap();
simplify(&mut n, false).unwrap();
assert_eq!(n, Node::try_from("(3y) / 2").unwrap());
```

`collect_like_terms` in `minicas::core::ast` does only the combination of like
terms and like factors.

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

let mut lhs = NodeInner::new_var("y");
make_subject(
    &mut lhs,
    &Node::try_from("3x + 2").unwrap(),
    &Node::try_from("x").unwrap(),
)
.unwrap();
assert_eq!(&lhs, Node::try_from("(y - 2) / 3").unwrap().as_inner());
```

When the rearrangement has more than one solution, the result uses `±`:

```rust
use minicas::prelude::*;
use minicas::algs::make_subject;

// The distance between two points, rearranged for x2.
let mut lhs = NodeInner::new_var("d");
make_subject(
    &mut lhs,
    &Node::try_from("sqrt(pow(x2 - x1, 2) + pow(y2 - y1, 2))").unwrap(),
    &Node::try_from("x2").unwrap(),
)
.unwrap();
assert_eq!(
    &lhs,
    Node::try_from("0 ± sqrt(pow(d, 2) - pow(y2 - y1, 2)) + x1")
        .unwrap()
        .as_inner(),
);
```

## Rewrite rules

The rules are TOML files in `crates/minicas-crs/rules/`, one file for each
class of rule: identities, negation, like terms, factoring, powers, roots,
fractions, absolute values, minimum and maximum, comparisons and piecewise
functions. The build script of `minicas-crs` validates each file and embeds
it in the crate. Each rule has:

- `match`: the predicate that selects the node. `match.op` is the operator.
  `op = 'cmp'` matches each comparison operator.
  `match.lhs` and `match.rhs` are predicates on the operands. `is` matches
  an expression with no variables whose value is in a class: `integer`,
  `even`, `odd`, `positive`, `negative`, `nonnegative` or `nonzero`. A list
  of classes, such as `is = ['integer', 'positive']`, needs each class.
- An action: `replace` (copy one node over another), `swap` (exchange two
  nodes) or `rewrite` (build a new node from a template). Each node is given
  by its path from the matched node, as a list of operand indices.
- `meta`: `is_simplify = true` puts the rule in the default set.
  `alt_form = true` marks an equivalent form that is not simpler.
  `commutative = true` also matches the node with its two operands in the
  other order. The operator must be `+`, `*`, `min` or `max`.
- `tests`: pairs of `{from, to}` expressions. The build script makes one
  test for each rule, and the test checks each pair.
- `no_match`: expressions that the predicate must not match. The test of the
  rule checks each expression.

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

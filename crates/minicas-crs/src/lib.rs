//! Mechanical simplification / factorization rules for algebraic expressions.
//!
//! Companion crate to [minicas_core].
//!
//! ```
//! # use minicas_crs::{RuleSet, simplify, simplify_with};
//! # use minicas_core::ast::Node;
//! let mut n: Node = "5x * 2x".parse().unwrap();
//! simplify(&mut n).unwrap();
//! assert_eq!(n, "10 * pow(x, 2)".parse().unwrap());
//!
//! // RuleSet::All also applies the factorisation rules.
//! let mut n: Node = "x * y + x".parse().unwrap();
//! simplify_with(&mut n, RuleSet::All).unwrap();
//! assert_eq!(n, "(y + 1) * x".parse().unwrap());
//! ```

use minicas_core::ast::{
    BinaryOp, Coefficients, ExpandLimits, Node, Order, cancel_by_expansion, collect_like_terms,
    collect_like_terms_with, factor_common_factors, prune_piecewise,
};
use minicas_core::pred::PredicateOp;
use minicas_core::rules::{ActionError, Rule, RuleSpec};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::LazyLock;
use toml::de;

include!(concat!(env!("OUT_DIR"), "/rules.rs"));

#[cfg(test)]
mod e2e;
#[cfg(test)]
mod numeric;
#[cfg(test)]
mod random;

/// Returns all CRS rules.
fn rules() -> BTreeMap<String, RuleSpec> {
    de::from_str::<BTreeMap<String, RuleSpec>>(RULES_SRC)
        .expect("build.rs checks that each rule file parses")
}

/// The rules, in order of name. A fixed order makes the result of
/// [simplify] the same in each process.
static RULES: LazyLock<BTreeMap<String, Rule>> = LazyLock::new(|| {
    rules()
        .into_iter()
        .map(|(name, spec)| {
            let rule = spec
                .try_into()
                .expect("build.rs checks that each rule spec converts to a rule");
            (name, rule)
        })
        .collect()
});

/// A rule with its name.
type NamedRule = (&'static str, &'static Rule);

/// The rules of a [RuleSet], grouped by the operation of the node that they
/// can match. Each list is in order of name.
///
/// Each rule requires one operation of the node, so most rules cannot match
/// a given node. [apply_rules] reads the list for the operation of the node
/// and does not test the other rules.
struct RuleIndex {
    /// For each operation that a rule requires, the rules that can match a
    /// node with that operation. [PredicateOp::Comparison] is not a key.
    by_op: HashMap<PredicateOp, Vec<NamedRule>>,
    /// The rules that can match a comparison whose operator is not a key
    /// of `by_op`.
    comparison: Vec<NamedRule>,
    /// The rules that can match a node whose operation is not a key of
    /// `by_op` and that is not a comparison.
    other: Vec<NamedRule>,
}

/// Returns true if the operation is a comparison operator.
fn is_comparison(op: PredicateOp) -> bool {
    matches!(op, PredicateOp::Binary(BinaryOp::Cmp(_)))
}

/// Returns true if a rule that requires the operation `rule_op` can match a
/// node with the operation `node_op`. `rule_op` is `None` for a rule that
/// accepts each operation.
fn can_match(rule_op: Option<PredicateOp>, node_op: PredicateOp) -> bool {
    rule_op.is_none_or(|rule_op| {
        rule_op == node_op || (rule_op == PredicateOp::Comparison && is_comparison(node_op))
    })
}

impl RuleIndex {
    /// Returns the index of the rules of the set.
    fn new(set: RuleSet) -> Self {
        let rules = || {
            RULES
                .iter()
                .filter(move |(_, rule)| set.contains(rule))
                .map(|(name, rule)| (name.as_str(), rule))
        };
        let by_op = rules()
            .filter_map(|(_, rule)| rule.op())
            .filter(|op| *op != PredicateOp::Comparison)
            .collect::<HashSet<_>>()
            .into_iter()
            .map(|op| {
                let matching = rules()
                    .filter(|(_, rule)| can_match(rule.op(), op))
                    .collect();
                (op, matching)
            })
            .collect();
        Self {
            by_op,
            comparison: rules()
                .filter(|(_, rule)| rule.op().is_none_or(|op| op == PredicateOp::Comparison))
                .collect(),
            other: rules().filter(|(_, rule)| rule.op().is_none()).collect(),
        }
    }

    /// Returns the index of the rules of the set. The function builds each
    /// index one time in a process.
    fn of(set: RuleSet) -> &'static Self {
        static DEFAULT: LazyLock<RuleIndex> = LazyLock::new(|| RuleIndex::new(RuleSet::Default));
        static ALL: LazyLock<RuleIndex> = LazyLock::new(|| RuleIndex::new(RuleSet::All));
        match set {
            RuleSet::Default => &DEFAULT,
            RuleSet::All => &ALL,
        }
    }

    /// Returns the rules of the set that can match the node, in order of
    /// name.
    fn candidates(&self, n: &Node) -> &[NamedRule] {
        match PredicateOp::of(n) {
            Some(op) => self.by_op.get(&op).map_or_else(
                || {
                    if is_comparison(op) {
                        &self.comparison
                    } else {
                        &self.other
                    }
                },
                Vec::as_slice,
            ),
            None => &self.other,
        }
    }
}

/// The maximum number of passes of the rules over the expression.
pub const MAX_PASSES: usize = 50;

/// An error from [simplify].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SimplifyError {
    /// A rule matched, but its action failed.
    #[error("rule `{rule}` failed")]
    Rule {
        rule: String,
        #[source]
        source: ActionError,
    },
    /// The expression still changed after [MAX_PASSES] passes. The rules can
    /// rewrite the expression in a cycle.
    #[error("the expression still changed after {MAX_PASSES} passes")]
    NoFixedPoint,
}

/// The set of rules that [simplify_with] applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuleSet {
    /// The simplification rules. [simplify] applies this set.
    Default,
    /// The simplification rules and the factorisation rules: each rule that
    /// is not an alternative form. Each pass also factors the sums with
    /// [factor_common_factors],
    /// which finds a common factor in any position of each term. The pass
    /// first multiplies out the products of a sum if terms then cancel, as
    /// [simplify] does. [Cancellation::Skip] removes that step and keeps the
    /// factorisation.
    ///
    /// No rule set contains an alternative form (`alt_form = true`), such as
    /// the rules that write a piecewise function as `min`, `max` or `abs`.
    /// An alternative form is not simpler, and some alternative forms undo
    /// each other.
    All,
}

impl RuleSet {
    /// Returns true if the set contains the rule.
    fn contains(self, rule: &Rule) -> bool {
        match self {
            Self::Default => rule.meta.is_simplify,
            Self::All => rule.meta.is_simplify || !rule.meta.alt_form,
        }
    }

    /// Returns the options for [simplify_with] that apply this set without
    /// the named rules. See [SimplifyOptions::without].
    ///
    /// # Errors
    ///
    /// Returns [UnknownRuleError] if no rule has one of the names.
    ///
    /// ```
    /// # use minicas_crs::{RuleSet, simplify_with};
    /// # use minicas_core::ast::Node;
    /// let mut n: Node = "pow(x, 1)".parse().unwrap();
    /// simplify_with(&mut n, RuleSet::Default.without(["elim-pow-1"]).unwrap()).unwrap();
    /// assert_eq!(n, "pow(x, 1)".parse().unwrap());
    /// ```
    pub fn without<'a>(
        self,
        names: impl IntoIterator<Item = &'a str>,
    ) -> Result<SimplifyOptions, UnknownRuleError> {
        SimplifyOptions::from(self).without(names)
    }
}

/// The error when a rule name is not the name of a CRS rule. The string is
/// the name.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("no rule has the name `{0}`")]
pub struct UnknownRuleError(pub String);

/// The cancellation step of a pass of [simplify_with]. The step multiplies
/// out the products of a sum if terms of the sum then cancel
/// ([cancel_by_expansion]).
///
/// The step is slow in comparison with the other steps of a pass, and it
/// changes few expressions. A caller that simplifies many expressions can
/// skip it.
///
/// ```
/// # use minicas_crs::{Cancellation, SimplifyOptions, simplify_with};
/// # use minicas_core::ast::Node;
/// let options = SimplifyOptions::default().cancellation(Cancellation::Skip);
/// let mut n: Node = "(x + 1) * (x - 1) - pow(x, 2) + 1".parse().unwrap();
/// simplify_with(&mut n, options).unwrap();
/// assert_ne!(n, Node::constant(0));
///
/// let options = SimplifyOptions::default().cancellation(Cancellation::Apply);
/// simplify_with(&mut n, options).unwrap();
/// assert_eq!(n, Node::constant(0));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Cancellation {
    /// Each pass applies the cancellation step. [simplify] uses this value.
    #[default]
    Apply,
    /// No pass applies the cancellation step. A sum keeps its products also
    /// if the terms of their expansion cancel. Like terms still combine, so
    /// `x * y - y * x` becomes 0.
    Skip,
}

/// The options of [simplify_with]: the rule set, the rules of the set that
/// do not apply, the form of the constant coefficient of a product, and the
/// cancellation step.
///
/// The default options apply [RuleSet::Default],
/// [Coefficients::Split] and [Cancellation::Apply], as [simplify] does. A [RuleSet] converts to the
/// options with that set and the other defaults.
///
/// ```
/// # use minicas_crs::{RuleSet, SimplifyOptions, simplify_with};
/// # use minicas_core::ast::{Coefficients, Node};
/// let options = SimplifyOptions::new(RuleSet::Default).coefficients(Coefficients::Whole);
/// let mut n: Node = "x / 2".parse().unwrap();
/// simplify_with(&mut n, options).unwrap();
/// let half = Node::constant(Node::try_from("1 / 2").unwrap().finite_eval(&()).unwrap());
/// assert_eq!(n, half * Node::var("x"));
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplifyOptions {
    rules: RuleSet,
    /// The names of the rules that do not apply. Each name is the key of a
    /// rule in [RULES].
    disabled: BTreeSet<&'static str>,
    coefficients: Coefficients,
    cancellation: Cancellation,
}

impl SimplifyOptions {
    /// Returns the options that apply the rule set, with no disabled rules,
    /// [Coefficients::Split] and [Cancellation::Apply].
    pub fn new(rules: RuleSet) -> Self {
        Self {
            rules,
            disabled: BTreeSet::new(),
            coefficients: Coefficients::Split,
            cancellation: Cancellation::Apply,
        }
    }

    /// Returns the options with the named rules disabled, in addition to
    /// the rules that are already disabled. The name of a rule is its table
    /// name in the TOML files, such as `elim-pow-1`.
    ///
    /// Each pass also combines like terms with [collect_like_terms]. That
    /// step removes a factor of 1 from a product and a term of 0 from a sum
    /// for all options. Thus `1 * x + 0` becomes `x` also when the rules
    /// `elim-mul-by-1` and `elim-add-with-0` are disabled.
    ///
    /// # Errors
    ///
    /// Returns [UnknownRuleError] if no rule has one of the names.
    ///
    /// ```
    /// # use minicas_crs::{RuleSet, SimplifyOptions, UnknownRuleError};
    /// let options = SimplifyOptions::new(RuleSet::Default);
    /// assert!(options.clone().without(["elim-mul-by-1"]).is_ok());
    /// assert_eq!(
    ///     options.without(["no-such-rule"]),
    ///     Err(UnknownRuleError("no-such-rule".to_string()))
    /// );
    /// ```
    pub fn without<'a>(
        self,
        names: impl IntoIterator<Item = &'a str>,
    ) -> Result<Self, UnknownRuleError> {
        names.into_iter().try_fold(self, |mut options, name| {
            let (key, _) = RULES
                .get_key_value(name)
                .ok_or_else(|| UnknownRuleError(name.to_string()))?;
            options.disabled.insert(key.as_str());
            Ok(options)
        })
    }

    /// Returns the options with the form of the constant coefficient of a
    /// product. See [collect_like_terms_with]. The passes of [simplify_with]
    /// use [Coefficients::Split]. With [Coefficients::Whole],
    /// [simplify_with] changes each coefficient to the whole form after the
    /// last pass.
    pub fn coefficients(self, coefficients: Coefficients) -> Self {
        Self {
            coefficients,
            ..self
        }
    }

    /// Returns the options with the cancellation step applied or skipped.
    /// See [Cancellation]. The value applies with each rule set and with
    /// each form of the coefficients.
    ///
    /// ```
    /// # use minicas_crs::{Cancellation, RuleSet, SimplifyOptions, simplify_with};
    /// # use minicas_core::ast::Node;
    /// let options = SimplifyOptions::new(RuleSet::Default).cancellation(Cancellation::Skip);
    /// let mut n: Node = "x * (y + 1) - x * y".parse().unwrap();
    /// simplify_with(&mut n, options).unwrap();
    /// assert_ne!(n, Node::var("x"));
    /// ```
    pub fn cancellation(self, cancellation: Cancellation) -> Self {
        Self {
            cancellation,
            ..self
        }
    }
}

impl Default for SimplifyOptions {
    fn default() -> Self {
        Self::new(RuleSet::Default)
    }
}

impl From<RuleSet> for SimplifyOptions {
    fn from(rules: RuleSet) -> Self {
        Self::new(rules)
    }
}

/// Simplifies the expression with the default rules. It applies the rules
/// and combines like terms until the expression does not change.
///
/// Each pass applies the rules, then combines the like terms of each sum and
/// the like factors of each product with
/// [collect_like_terms]. [SimplifyOptions] can disable rules and select the
/// form of the constant coefficients. The pass then
/// removes the arms of each piecewise function that do not change its value
/// with [prune_piecewise].
///
/// The pass also multiplies out the products in a sum, if terms of the sum
/// then cancel
/// ([cancel_by_expansion]). A sum
/// with no terms that cancel keeps its products. Use [expand] to multiply
/// out each product. [SimplifyOptions::cancellation] can skip this step.
///
/// # Errors
///
/// Returns [SimplifyError::Rule] if the action of a rule fails, and
/// [SimplifyError::NoFixedPoint] if the expression still changes after
/// [MAX_PASSES] passes. The node can be partly simplified when an error occurs.
///
/// ```
/// # use minicas_crs::simplify;
/// # use minicas_core::ast::Node;
/// let mut n: Node = "(a - a) / b".parse().unwrap();
/// simplify(&mut n).unwrap();
/// assert_eq!(n, Node::constant(0));
///
/// let mut n: Node = "x + y - x + 2y".parse().unwrap();
/// simplify(&mut n).unwrap();
/// assert_eq!(n, 3 * Node::var("y"));
///
/// let mut n: Node = "(x + 1) * (x - 1) - pow(x, 2) + 1".parse().unwrap();
/// simplify(&mut n).unwrap();
/// assert_eq!(n, Node::constant(0));
/// ```
pub fn simplify(n: &mut Node) -> Result<(), SimplifyError> {
    simplify_with(n, RuleSet::Default)
}

/// Simplifies the expression with the options. A [RuleSet] is also valid
/// options. See [simplify] and [SimplifyOptions].
///
/// # Errors
///
/// Returns the same errors as [simplify].
///
/// ```
/// # use minicas_crs::{RuleSet, simplify_with};
/// # use minicas_core::ast::Node;
/// let mut n: Node = "a * x + b * x".parse().unwrap();
/// simplify_with(&mut n, RuleSet::All).unwrap();
/// assert_eq!(n, "(a + b) * x".parse().unwrap());
/// ```
pub fn simplify_with(
    n: &mut Node,
    options: impl Into<SimplifyOptions>,
) -> Result<(), SimplifyError> {
    let options = options.into();
    let sums = match (options.rules, options.cancellation) {
        (RuleSet::Default, Cancellation::Apply) => Sums::Cancel,
        (RuleSet::Default, Cancellation::Skip) => Sums::Keep,
        (RuleSet::All, Cancellation::Apply) => Sums::CancelAndFactor,
        (RuleSet::All, Cancellation::Skip) => Sums::Factor,
    };
    match options.coefficients {
        Coefficients::Split => to_fixed_point(n, &options, sums),
        // The passes build each coefficient in the split form, so the
        // whole form is the last step. The rules can change an expression
        // in the whole form again, so the passes and the last step repeat
        // until the expression does not change.
        Coefficients::Whole => {
            for _ in 0..MAX_PASSES {
                let before = n.clone();
                to_fixed_point(n, &options, sums)?;
                let fixed_point = n.clone();
                whole_coefficients(n)?;
                if *n == before || is_whole_form_of(n, &fixed_point, &options)? {
                    return Ok(());
                }
            }
            Err(SimplifyError::NoFixedPoint)
        }
    }
}

/// Changes each constant coefficient of a product in the expression to the
/// whole form.
///
/// # Errors
///
/// Returns [SimplifyError::NoFixedPoint] if the expression still changes
/// after [MAX_PASSES] passes.
fn whole_coefficients(n: &mut Node) -> Result<(), SimplifyError> {
    (0..MAX_PASSES)
        .find(|_| !collect_like_terms_with(n, Coefficients::Whole))
        .map(|_| ())
        .ok_or(SimplifyError::NoFixedPoint)
}

/// Returns true if the passes change `whole` to `fixed_point` and the rules
/// do not match `whole`. `fixed_point` is an expression that a pass does not
/// change, and `whole` is its whole form.
///
/// In that case, the first pass over `whole` only combines the like terms,
/// and the result is `fixed_point` again. So [simplify_with] does not have
/// to apply the passes to `whole`: the next whole form is `whole` itself.
///
/// # Errors
///
/// Returns [SimplifyError::Rule] if the action of a rule fails.
fn is_whole_form_of(
    whole: &Node,
    fixed_point: &Node,
    options: &SimplifyOptions,
) -> Result<bool, SimplifyError> {
    if whole == fixed_point {
        return Ok(true);
    }
    let mut split = whole.clone();
    if apply_rules(&mut split, options)? {
        return Ok(false);
    }
    collect_like_terms(&mut split);
    Ok(split == *fixed_point)
}

/// Multiplies out each product of sums and each power of a sum in the
/// expression, then simplifies the result with the default rules.
///
/// `(a + b) * (c + d)` becomes `a * c + a * d + b * c + b * d`. See
/// [expand] for the products that the function
/// does not multiply out. The function uses the default
/// [ExpandLimits], so a product with a
/// large expansion stays unchanged.
///
/// # Errors
///
/// Returns the same errors as [simplify].
///
/// ```
/// # use minicas_crs::expand;
/// # use minicas_core::ast::Node;
/// let mut n: Node = "(x + 1) * (x - 1)".parse().unwrap();
/// expand(&mut n).unwrap();
/// assert_eq!(n, "pow(x, 2) - 1".parse().unwrap());
///
/// let mut n: Node = "pow(a + b, 2)".parse().unwrap();
/// expand(&mut n).unwrap();
/// assert_eq!(n, "pow(a, 2) + 2 * a * b + pow(b, 2)".parse().unwrap());
/// ```
pub fn expand(n: &mut Node) -> Result<(), SimplifyError> {
    to_fixed_point(n, &SimplifyOptions::default(), Sums::Expand)
}

/// The operation that a pass applies to the sums of the expression after
/// the rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sums {
    /// Do not change the sums.
    Keep,
    /// Multiply out the products of a sum only if terms then cancel.
    Cancel,
    /// Move the common factors out of each sum.
    Factor,
    /// As [Sums::Cancel], then move the common factors out of each sum.
    CancelAndFactor,
    /// Multiply out each product.
    Expand,
}

/// Applies passes of the rules and of the operation on sums until the
/// expression does not change.
fn to_fixed_point(
    n: &mut Node,
    options: &SimplifyOptions,
    sums: Sums,
) -> Result<(), SimplifyError> {
    // True if the operation on sums did not change the expression in the
    // last pass.
    let mut sums_unchanged = false;
    for _ in 0..MAX_PASSES {
        let changed = apply_rules_and_collect(n, options)?;
        // If the operation on sums did not change the expression in the
        // last pass, and the expression did not change in this pass, the
        // operation gets the same expression again. It does not change that
        // expression, so skip it.
        let sums_changed = (changed || !sums_unchanged) && apply_to_sums(n, sums);
        if !(changed || sums_changed) {
            return Ok(());
        }
        sums_unchanged = !sums_changed;
    }
    Err(SimplifyError::NoFixedPoint)
}

/// Applies each enabled rule once to each node of `n`, in order of name.
/// Returns true if a rule matched.
fn apply_rules(n: &mut Node, options: &SimplifyOptions) -> Result<bool, SimplifyError> {
    let index = RuleIndex::of(options.rules);
    let mut rule_matched = false;
    let mut error = None;

    // walk_mut cannot stop early. After an error, skip the remaining nodes.
    n.walk_mut(Order::Post, &mut |n| {
        if error.is_some() {
            return;
        }
        match apply_rules_to_node(n, index, options) {
            Ok(matched) => rule_matched |= matched,
            Err(e) => error = Some(e),
        }
    });

    error.map_or(Ok(rule_matched), Err)
}

/// Applies each enabled rule once to the node `n` itself, in order of name.
/// Returns true if a rule matched.
fn apply_rules_to_node(
    n: &mut Node,
    index: &RuleIndex,
    options: &SimplifyOptions,
) -> Result<bool, SimplifyError> {
    // The name of the last rule that matched.
    let mut last_match = None;
    while let Some(name) = apply_next_rule(n, index, options, last_match)? {
        last_match = Some(name);
    }
    Ok(last_match.is_some())
}

/// Applies to the node `n` the first enabled rule that matches it and that
/// has a name after `after`. Returns the name of the rule, or `None` if no
/// such rule matches.
///
/// A rule can change the operation of the node. The caller calls the
/// function again after a match, so the rules after that rule come from the
/// list for the new operation.
fn apply_next_rule(
    n: &mut Node,
    index: &RuleIndex,
    options: &SimplifyOptions,
    after: Option<&str>,
) -> Result<Option<&'static str>, SimplifyError> {
    let candidates = index.candidates(n);
    let start = after.map_or(0, |after| {
        candidates.partition_point(|(name, _)| *name <= after)
    });
    for (name, rule) in &candidates[start..] {
        if options.disabled.contains(name) {
            continue;
        }
        let matched = rule.eval(n).map_err(|source| SimplifyError::Rule {
            rule: name.to_string(),
            source,
        })?;
        if matched {
            return Ok(Some(name));
        }
    }
    Ok(None)
}

/// Applies each enabled rule once to each node of `n`, then combines like
/// terms and removes the arms of piecewise functions that do not change the
/// value. Returns true if the expression changed.
fn apply_rules_and_collect(n: &mut Node, options: &SimplifyOptions) -> Result<bool, SimplifyError> {
    let rule_matched = apply_rules(n, options)?;
    let collected = collect_like_terms(n);
    let pruned = prune_piecewise(n);
    Ok(rule_matched || collected || pruned)
}

/// Applies the operation to the sums of the expression. Returns true if the
/// expression changed.
fn apply_to_sums(n: &mut Node, sums: Sums) -> bool {
    let limits = ExpandLimits::default();
    match sums {
        Sums::Keep => false,
        Sums::Cancel => cancel_by_expansion(n, &limits),
        Sums::Factor => factor_common_factors(n),
        // Cancel first. A cancellation removes terms and factorisation
        // never adds terms, so the two operations do not alternate.
        Sums::CancelAndFactor => {
            let cancelled = cancel_by_expansion(n, &limits);
            let factored = factor_common_factors(n);
            cancelled || factored
        }
        Sums::Expand => minicas_core::ast::expand(n, &limits),
    }
}

#[cfg(test)]
fn do_test_rule(name: &str) {
    let rule = RULES.get(name).expect("rule doesnt exist");
    if let Err(e) = rule.self_test() {
        panic!("{e}");
    }
}

#[cfg(test)]
#[test]
fn test_simplify_rules() {
    // Shouldnt try and do constant folding
    let mut n = Node::try_from("1 + 1").unwrap();
    simplify(&mut n).unwrap();
    assert_eq!(n, Node::try_from("1 + 1").unwrap());

    // Two steps: a-a to 0, then 0/b to 0.
    let mut n = Node::try_from("(a - a) / b").unwrap();
    simplify(&mut n).unwrap();
    assert_eq!(n, Node::try_from("0").unwrap());

    // Combining coefficients
    let mut n = Node::try_from("3 * 5x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("15x").unwrap());

    let mut n = Node::try_from("5x -- 2x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("7x").unwrap());
    let mut n = Node::try_from("5x * 2x").unwrap();
    simplify_with(&mut n, RuleSet::All).unwrap();
    assert_eq!(n, Node::try_from("10 * pow(x, 2)").unwrap());
}

#[cfg(test)]
mod options_tests {
    use super::*;
    use minicas_core::TyValue;
    use num::BigRational;

    /// Returns the product of the constant `numer / denom` and `x`.
    fn times_x(numer: i64, denom: i64) -> Node {
        Node::constant(TyValue::Rational(BigRational::new(
            numer.into(),
            denom.into(),
        ))) * Node::var("x")
    }

    /// Returns `s` simplified with the options.
    fn simplified(s: &str, options: impl Into<SimplifyOptions>) -> Node {
        let mut n = Node::try_from(s).unwrap();
        simplify_with(&mut n, options).unwrap();
        n
    }

    #[test]
    fn disabled_rules_do_not_apply() {
        let options = RuleSet::All.without(["elim-pow-1", "elim-pow-0"]).unwrap();
        assert_eq!(
            simplified("pow(x, 1) + pow(y, 0)", options.clone()),
            Node::try_from("pow(x, 1) + pow(y, 0)").unwrap()
        );
        assert_eq!(simplified("x * 0", options), Node::try_from("0").unwrap());
        assert_eq!(
            simplified("pow(x, 1) + pow(y, 0)", RuleSet::All),
            Node::try_from("x + 1").unwrap()
        );
    }

    #[test]
    fn like_terms_remove_neutral_constants_with_disabled_rules() {
        let options = RuleSet::Default
            .without(["elim-mul-by-1", "elim-add-with-0"])
            .unwrap();
        assert_eq!(simplified("1 * x + 0", options), Node::var("x"));
    }

    #[test]
    fn unknown_rule_is_an_error() {
        assert_eq!(
            RuleSet::All.without(["elim-mul-by-1", "no-such-rule"]),
            Err(UnknownRuleError("no-such-rule".to_string()))
        );
    }

    #[test]
    fn whole_coefficient_stays_in_front() {
        let whole = SimplifyOptions::new(RuleSet::Default).coefficients(Coefficients::Whole);
        let all = SimplifyOptions::new(RuleSet::All).coefficients(Coefficients::Whole);
        for options in [whole, all] {
            assert_eq!(simplified("x / 2", options.clone()), times_x(1, 2));
            assert_eq!(simplified("1 / 2 * x", options.clone()), times_x(1, 2));
            assert_eq!(simplified("x / 4 + x / 4", options.clone()), times_x(1, 2));
            assert_eq!(simplified("3x / 4", options.clone()), times_x(3, 4));
            let mut n = times_x(1, 2);
            simplify_with(&mut n, options).unwrap();
            assert_eq!(n, times_x(1, 2));
        }
        assert_eq!(
            simplified("1 / 2 * x", RuleSet::Default),
            Node::try_from("x / 2").unwrap()
        );
    }

    /// Returns each combination of rule set and form of the coefficients,
    /// with the cancellation step.
    fn each_options(cancellation: Cancellation) -> impl Iterator<Item = SimplifyOptions> {
        [RuleSet::Default, RuleSet::All]
            .into_iter()
            .flat_map(|rules| {
                [Coefficients::Split, Coefficients::Whole]
                    .map(|coefficients| SimplifyOptions::new(rules).coefficients(coefficients))
            })
            .map(move |options| options.cancellation(cancellation))
    }

    #[test]
    fn skipped_cancellation_keeps_products_that_cancel() {
        let s = "(x + 1) * (x - 1) - pow(x, 2) + 1";
        each_options(Cancellation::Skip)
            .for_each(|options| assert_ne!(simplified(s, options), Node::constant(0)));
        each_options(Cancellation::Apply)
            .for_each(|options| assert_eq!(simplified(s, options), Node::constant(0)));
    }

    #[test]
    fn cancellation_applies_by_default() {
        assert_eq!(
            SimplifyOptions::default(),
            SimplifyOptions::default().cancellation(Cancellation::Apply)
        );
        assert_eq!(
            SimplifyOptions::from(RuleSet::All),
            SimplifyOptions::new(RuleSet::All).cancellation(Cancellation::Apply)
        );
    }

    #[test]
    fn skipped_cancellation_keeps_the_other_steps() {
        each_options(Cancellation::Skip).for_each(|options| {
            assert_eq!(
                simplified("x * y + z - y * x", options.clone()),
                Node::var("z")
            );
            assert_eq!(simplified("(a - a) / b", options), Node::constant(0));
        });
        let all = SimplifyOptions::new(RuleSet::All).cancellation(Cancellation::Skip);
        assert_eq!(
            simplified("a * x + b * x", all.clone()),
            simplified("a * x + b * x", RuleSet::All)
        );
        let whole = all.coefficients(Coefficients::Whole);
        assert_eq!(simplified("x / 4 + x / 4", whole), times_x(1, 2));
    }
}

use crate::ast::{EvalContext, EvalContextInterval, EvalError, EvalIter, IntervalIter, Node, Var};
use crate::{EnumTy, Ty, TyValue, Variant};
use std::fmt;

/// An error from the construction of an [Embed].
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum EmbedError {
    /// The number of entries is not the number of variants.
    #[error("the enumeration has {expected} variants, but there are {found} entries")]
    EntryCount {
        /// The number of variants of the enumeration type.
        expected: usize,
        /// The number of entries.
        found: usize,
    },
    /// Two entries have different types.
    #[error("the entries have different types: {0} and {1}")]
    DifferentEntryTypes(Ty, Ty),
}

/// AST object representing an embedding: a table with one entry for each
/// variant of an enumeration type. A variable selects the entry.
///
/// The value of the embedding is the value of the entry for the variant
/// that the variable has. The selection is one indexed lookup. Only the
/// selected entry is evaluated.
///
/// The selector is always a variable. The table always has one entry for
/// each variant, in the order of the type. The entries are the direct
/// subexpressions of the node. The selector is not a subexpression.
///
/// ```
/// # use minicas_core::{EnumTy, TyValue, ast::{Embed, Node}};
/// let answer = EnumTy::new(["Yes", "No", "Maybe"]).unwrap();
/// let embed = Embed::new("a", answer.clone(), [3.into(), 5.into(), Node::var("m")]).unwrap();
/// assert_eq!(embed.to_string(), "a[Yes: 3, No: 5, Maybe: m]");
///
/// let n = Node::from(embed) * 2;
/// assert_eq!(n, "a[Yes: 3, No: 5, Maybe: m] * 2".parse().unwrap());
/// let no = TyValue::from(answer.variant("No").unwrap());
/// assert_eq!(n.finite_eval(&[("a", no)]), Ok(10.into()));
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Embed {
    /// The variable that selects the entry. Its type is the enumeration
    /// type of the table.
    pub(crate) selector: Var,
    /// One entry for each variant, in the order of the type.
    pub(crate) entries: Vec<Node>,
}

impl Embed {
    /// Returns an embedding. `selector` is the identifier of the variable
    /// that selects the entry. `entries` has one expression for each
    /// variant of `ty`, in the order of the type.
    ///
    /// # Errors
    ///
    /// Returns [EmbedError::EntryCount] if the number of entries is not
    /// the number of variants, and [EmbedError::DifferentEntryTypes] if
    /// two entries have known types that are different.
    ///
    /// ```
    /// # use minicas_core::{EnumTy, ast::{Embed, EmbedError}};
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// assert_eq!(
    ///     Embed::new("a", answer, [1.into()]),
    ///     Err(EmbedError::EntryCount { expected: 2, found: 1 })
    /// );
    /// ```
    pub fn new<S: Into<String>>(
        selector: S,
        ty: EnumTy,
        entries: impl IntoIterator<Item = Node>,
    ) -> Result<Self, EmbedError> {
        let entries: Vec<Node> = entries.into_iter().collect();
        if entries.len() != ty.len() {
            return Err(EmbedError::EntryCount {
                expected: ty.len(),
                found: entries.len(),
            });
        }
        let embed = Self {
            selector: Var::new_with_type(selector, Ty::Enum(ty)),
            entries,
        };
        match embed.entry_ty() {
            Ok(_) => Ok(embed),
            Err((a, b)) => Err(EmbedError::DifferentEntryTypes(a, b)),
        }
    }

    /// Returns the type of the entries, or `None` if no entry has a known
    /// type.
    ///
    /// # Errors
    ///
    /// Returns the two types if two entries have known types that are
    /// different.
    pub(crate) fn entry_ty(&self) -> Result<Option<Ty>, (Ty, Ty)> {
        self.entries
            .iter()
            .filter_map(Node::returns)
            .try_fold(None, |known, ty| match known {
                Some(first) if first != ty => Err((first, ty)),
                _ => Ok(Some(ty)),
            })
    }

    /// Returns the type of the value of the embedding: the type of the
    /// first entry that has a known type.
    pub(crate) fn returns(&self) -> Option<Ty> {
        self.entries.iter().find_map(Node::returns)
    }

    /// Returns the variable that selects the entry.
    pub fn selector(&self) -> &Var {
        &self.selector
    }

    /// Returns the enumeration type of the selector.
    pub fn ty(&self) -> &EnumTy {
        match &self.selector.ty {
            Some(Ty::Enum(ty)) => ty,
            _ => unreachable!("the constructor gives the selector an enumeration type"),
        }
    }

    /// Returns each variant of the type with its entry, in the order of
    /// the type.
    ///
    /// ```
    /// # use minicas_core::{EnumTy, ast::{Embed, Node}};
    /// let answer = EnumTy::new(["Yes", "No"]).unwrap();
    /// let embed = Embed::new("a", answer, [1.into(), 2.into()]).unwrap();
    /// let table: Vec<_> = embed.entries().map(|(v, n)| format!("{v}={n}")).collect();
    /// assert_eq!(table, vec!["Yes=1", "No=2"]);
    /// ```
    pub fn entries(&self) -> impl ExactSizeIterator<Item = (Variant, &Node)> {
        self.ty().variants().zip(&self.entries)
    }

    /// Returns the entry for the variant, or `None` if the variant is not
    /// of the enumeration type of the selector.
    pub fn entry(&self, variant: &Variant) -> Option<&Node> {
        (variant.ty() == self.ty()).then(|| &self.entries[variant.index()])
    }

    /// Returns the entry for the variant. The entry can change. Returns
    /// `None` if the variant is not of the enumeration type of the
    /// selector.
    pub fn entry_mut(&mut self, variant: &Variant) -> Option<&mut Node> {
        (variant.ty() == self.ty()).then(|| &mut self.entries[variant.index()])
    }

    /// Returns the position of the entry that a value of the selector
    /// selects.
    ///
    /// # Errors
    ///
    /// Returns [EvalError::UnexpectedType] if the value is not a variant of
    /// the enumeration type of the selector.
    fn position(&self, value: &TyValue) -> Result<usize, EvalError> {
        match value {
            TyValue::Variant(v) if v.ty() == self.ty() => Ok(v.index()),
            _ => Err(EvalError::UnexpectedType(vec![value.ty()])),
        }
    }

    /// Returns the position of the entry that the context selects.
    ///
    /// # Errors
    ///
    /// Returns [EvalError::UnknownIdent] if the context has no value for
    /// the selector, and [EvalError::UnexpectedType] if the value is not a
    /// variant of the enumeration type of the selector.
    pub(crate) fn selected_position<C: EvalContext + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<usize, EvalError> {
        ctx.resolve_var(self.selector.ident())
            .ok_or_else(|| EvalError::UnknownIdent(self.selector.ident().to_string()))
            .and_then(|value| self.position(value))
    }

    /// Returns the entry that the context selects. See
    /// [Embed::selected_position] for the errors.
    fn selected<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<&Node, EvalError> {
        self.selected_position(ctx)
            .map(|position| &self.entries[position])
    }

    /// Computes a single finite solution, if possible.
    pub(crate) fn finite_eval<C: EvalContext + ?Sized>(&self, c: &C) -> Result<TyValue, EvalError> {
        self.selected(c)?.finite_eval(c)
    }

    pub(crate) fn eval<C: EvalContext + ?Sized>(&self, ctx: &C) -> Result<EvalIter<'_>, EvalError> {
        self.selected(ctx)?.eval(ctx)
    }

    /// Returns the intervals of each entry that the interval of the
    /// selector can select. The interval of the selector is a pair of
    /// variants. It selects the two variants and each variant between them
    /// in the order of the type.
    pub(crate) fn eval_interval<C: EvalContextInterval + ?Sized>(
        &self,
        ctx: &C,
    ) -> Result<IntervalIter<'_>, EvalError> {
        let (low, high) = ctx
            .resolve_var(self.selector.ident())
            .ok_or_else(|| EvalError::UnknownIdent(self.selector.ident().to_string()))?;
        let (low, high) = (self.position(low)?, self.position(high)?);
        let intervals = self.entries[low.min(high)..=low.max(high)]
            .iter()
            .map(|entry| entry.eval_interval(ctx))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Box::new(intervals.into_iter().flatten()))
    }
}

impl fmt::Display for Embed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let entries: Vec<String> = self
            .entries()
            .map(|(variant, entry)| format!("{variant}: {entry}"))
            .collect();
        write!(f, "{}[{}]", self.selector, entries.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{NodeIndex, Observation, TypeError, fold, typecheck};

    fn answer() -> EnumTy {
        EnumTy::new(["Yes", "No", "Maybe"]).unwrap()
    }

    fn variant(name: &str) -> TyValue {
        answer().variant(name).unwrap().into()
    }

    fn parse(text: &str) -> Node {
        Node::try_from(text).unwrap()
    }

    #[test]
    fn text_gives_the_same_expression_when_parsed_again() {
        for text in [
            "a[Yes: 1, No: 2, Maybe: 3]",
            "a[Yes: 3 / 2, No: -2, Maybe: 0] * x + 1",
            "-a[Yes: x + 1, No: b[On: 1, Off: y], Maybe: {1 if x > 0; otherwise 2}]",
            "pow(a1[snake_case: 1, _x2: 2], 2)",
            "a[Yes: x > 1, No: true, Maybe: false]",
        ] {
            let n = parse(text);
            assert_eq!(n.to_string(), text);
            assert_eq!(parse(&n.to_string()), n);
        }
        // The table follows the identifier with no space.
        assert!(Node::try_from("a [Yes: 1]").is_err());
    }

    #[test]
    fn parsed_embedding_has_the_type_of_its_variant_names() {
        let n = parse("a[ Yes : 1.5 ,No:-2, Maybe: x ]");
        let embed = n.as_embed().unwrap();
        assert_eq!(embed.ty(), &answer());
        assert_eq!(embed.selector().ident(), "a");
        assert_eq!(embed.selector().returns(), Some(Ty::Enum(answer())));
        assert_eq!(
            embed.entry(&answer().variant("Maybe").unwrap()),
            Some(&Node::var("x"))
        );
        assert_eq!(n.returns(), Some(Ty::Rational));
    }

    #[test]
    fn invalid_tables_do_not_parse() {
        use crate::EnumTyError;
        use crate::ast::ParseError;
        assert_eq!(
            Node::try_from("a[Yes: 1, Yes: 2]"),
            Err(ParseError::Enum(EnumTyError::DuplicateVariant(
                "Yes".to_string()
            )))
        );
        assert_eq!(
            Node::try_from("a[Yes: 1, No: true]"),
            Err(ParseError::Embed(EmbedError::DifferentEntryTypes(
                Ty::Rational,
                Ty::Bool
            )))
        );
        assert!(Node::try_from("a[]").is_err());
        assert!(Node::try_from("a[Yes 1]").is_err());
        assert!(Node::try_from("a[1: 1]").is_err());
    }

    #[test]
    fn value_is_the_value_of_the_selected_entry() {
        let n = parse("a[Yes: x + 1, No: 1 / 0, Maybe: 7] * 2");
        let ctx = |name: &str| [("a", variant(name)), ("x", 4.into())];
        assert_eq!(n.finite_eval(&ctx("Yes")), Ok(10.into()));
        assert_eq!(n.finite_eval(&ctx("Maybe")), Ok(14.into()));
        // Only the selected entry is evaluated.
        assert_eq!(n.finite_eval(&ctx("No")), Err(EvalError::DivByZero));
        let values: Result<Vec<_>, _> = n.eval(&ctx("Yes")).unwrap().collect();
        assert_eq!(values, Ok(vec![10.into()]));
    }

    #[test]
    fn selector_must_be_a_variant_of_the_type() {
        let n = parse("a[Yes: 1, No: 2, Maybe: 3]");
        assert_eq!(
            n.finite_eval(&()),
            Err(EvalError::UnknownIdent("a".to_string()))
        );
        assert_eq!(
            n.finite_eval(&[("a", TyValue::from(1))]),
            Err(EvalError::UnexpectedType(vec![Ty::Rational]))
        );
        // The same name at the same position in a different type is not
        // accepted.
        let other = EnumTy::new(["Yes", "No"]).unwrap();
        assert_eq!(
            n.finite_eval(&[("a", TyValue::from(other.variant("Yes").unwrap()))]),
            Err(EvalError::UnexpectedType(vec![Ty::Enum(other)]))
        );
    }

    #[test]
    fn interval_evaluation_gives_the_intervals_of_the_selected_entries() {
        let n = parse("a[Yes: x, No: 10, Maybe: -x]");
        let x = (TyValue::from(1), TyValue::from(2));
        let intervals = |low: &str, high: &str| {
            n.eval_interval(&[("a", (variant(low), variant(high))), ("x", x.clone())])
                .unwrap()
                .collect::<Result<Vec<_>, _>>()
        };
        assert_eq!(intervals("Yes", "Yes"), Ok(vec![(1.into(), 2.into())]));
        assert_eq!(
            intervals("No", "Maybe"),
            Ok(vec![(10.into(), 10.into()), ((-2).into(), (-1).into())])
        );
        assert_eq!(intervals("Maybe", "No"), intervals("No", "Maybe"));
        assert_eq!(intervals("Yes", "Maybe").map(|i| i.len()), Ok(3));
    }

    #[test]
    fn trace_reaches_only_the_selected_entry() {
        let n = parse("a[Yes: x + 1, No: 1 / 0, Maybe: 7]");
        let index = NodeIndex::new(&n);
        assert_eq!(index.node_count(), 8);
        let trace = n.trace(&[("a", variant("Maybe")), ("x", 4.into())]);
        assert_eq!(trace.root(), &Observation::Value(7.into()));
        let reached: Vec<bool> = trace
            .iter()
            .map(|(_, o)| !matches!(o, Observation::NotReached))
            .collect();
        assert_eq!(
            reached,
            vec![true, false, false, false, false, false, false, true]
        );

        let trace = n.trace(&[("x", TyValue::from(4))]);
        assert_eq!(
            trace.root(),
            &Observation::Error(EvalError::UnknownIdent("a".to_string()))
        );
        assert!(
            trace
                .iter()
                .skip(1)
                .all(|(_, o)| matches!(o, Observation::NotReached))
        );
    }

    #[test]
    fn entries_are_the_subexpressions() {
        let n = parse("a[Yes: x, No: 2, Maybe: y] + 1");
        assert_eq!(n.get([0, 1]), Some(&Node::constant(2)));
        assert_eq!(n.get([0, 3]), None);
        let mut changed = n.clone();
        *changed.get_mut([0, 1]).unwrap() = Node::constant(5);
        assert_eq!(changed, parse("a[Yes: x, No: 5, Maybe: y] + 1"));
        // The selector is a use of a variable, but it is not a node.
        assert_eq!(n.iter().filter_map(Node::as_var).count(), 2);
        assert_eq!(n.variables().count(), 3);
    }

    #[test]
    fn type_check_reports_wrong_uses() {
        assert_eq!(
            typecheck(&parse("a[Yes: 1, No: x] * a[Yes: 2, No: 3]")),
            Ok(())
        );
        assert!(matches!(
            typecheck(&parse("a[Yes: 1, No: 2] + b[Yes: true, No: false]")),
            Err(TypeError::BinaryIncompatible(..))
        ));
        // One variable cannot select from two enumeration types.
        assert!(matches!(
            typecheck(&parse("a[Yes: 1, No: 2] + a[On: 1, Off: 2]")),
            Err(TypeError::VariableDifferentTypes(..))
        ));
        // A variable that selects an entry cannot be an operand.
        assert!(matches!(
            typecheck(&parse("a[Yes: 1, No: a]")),
            Err(TypeError::VariableDifferentTypes(..))
        ));
        // A change to an entry can give the entries different types.
        let mut n = parse("a[Yes: 1, No: 2]");
        *n.get_mut([1]).unwrap() = Node::constant(true);
        assert_eq!(
            typecheck(&n),
            Err(TypeError::EmbedDifferentEntryTypes(Ty::Rational, Ty::Bool))
        );
    }

    #[test]
    fn fold_keeps_an_embedding_with_different_entries() {
        let mut n = parse("a[Yes: 1 + 1, No: 3 * 1]");
        assert_eq!(fold(&mut n), Ok(()));
        assert_eq!(n, parse("a[Yes: 2, No: 3]"));

        let mut n = parse("a[Yes: 1 ± 1, No: 1 ± 1]");
        assert_eq!(fold(&mut n), Ok(()));
        assert_eq!(n, parse("a[Yes: 1 ± 1, No: 1 ± 1]"));
    }

    #[test]
    fn algorithms_keep_the_values_of_an_expression_with_an_embedding() {
        use crate::ast::{ExpandLimits, collect_like_terms, expand, factor_common_factors};
        use crate::testing::{Operators, difference, expressions};
        /// A function that changes an expression and keeps its values.
        type Algorithm = fn(&mut Node);
        let parts = expressions(0x3b3d, 900, 3, Operators::Polynomial);
        let mut changed = 0;
        for part in parts.chunks_exact(3) {
            let original = parse(&format!(
                "(s[Yes: {}, No: {}, Maybe: 2] + {}) * (s[Yes: 1, No: x, Maybe: 2] + x)",
                part[0], part[1], part[2]
            ));
            let algorithms: [(&str, Algorithm); 4] = [
                ("fold", |n| {
                    // A constant subexpression with no value is not folded.
                    let _errors = fold(n);
                }),
                ("expand", |n| {
                    expand(n, &ExpandLimits::default());
                }),
                ("collect_like_terms", |n| {
                    collect_like_terms(n);
                }),
                ("factor_common_factors", |n| {
                    factor_common_factors(n);
                }),
            ];
            for (name, algorithm) in algorithms {
                let mut n = original.clone();
                algorithm(&mut n);
                assert_eq!(difference(&original, &n), None, "after {name}");
                changed += usize::from(n != original);
            }
        }
        assert!(changed > 300, "only {changed} expressions changed");
    }
}

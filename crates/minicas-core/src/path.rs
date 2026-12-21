/// The path from the root of an expression to one of its subexpressions.
///
/// A path is a sequence of steps. Each step is the index of a direct
/// subexpression, as [Node::children](crate::ast::Node::children) gives
/// them. [Node::get](crate::ast::Node::get) describes the meaning of each
/// index. An empty path identifies the root.
///
/// Most paths in an expression are short, and most steps are 0 or 1,
/// because unary and binary operations have one or two operands. The type
/// therefore has two representations:
///
/// - [Path::Opt] packs the steps into one `u64` and does not allocate.
/// - [Path::Vec] keeps the steps in a `Vec<usize>`.
///
/// [Path::push] starts with [Path::Opt]. It changes the path to [Path::Vec]
/// when a step is larger than 3 or when the `u64` has no space for one more
/// step. The change does not go back. Equality and hashing compare only the
/// steps, so the same steps in the two representations are equal.
///
/// ```
/// # use minicas_core::Path;
/// let mut path = Path::default();
/// path.push(1);
/// path.push(0);
/// assert!(matches!(path, Path::Opt(..)));
/// assert_eq!(path.iter().collect::<Vec<_>>(), vec![1, 0]);
///
/// // A piecewise function can have more than four direct subexpressions.
/// path.push(4);
/// assert!(matches!(path, Path::Vec(_)));
/// assert_eq!(path, Path::Vec(vec![1, 0, 4]));
/// ```
#[derive(Debug, Clone, Eq)]
pub enum Path {
    /// The compact representation, for at most 16 steps from 0 to 3.
    ///
    /// The first field holds one step in each group of 4 bits, with the
    /// last step in the least significant group. In each group, bits 1 and
    /// 2 hold the step. Bit 0 is set only for a step of 0, so a group is
    /// never zero. Bit 3 is not used. The second field is the number of
    /// steps.
    Opt(u64, usize),
    /// The general representation, for steps of any size and paths of any
    /// length.
    Vec(Vec<usize>),
}

impl Default for Path {
    fn default() -> Self {
        Self::Opt(0, 0)
    }
}

impl PartialEq for Path {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

// Equality compares the steps, not the representation. `Opt` and `Vec` can
// hold the same path, so the hash must also use only the steps.
impl std::hash::Hash for Path {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.iter().for_each(|step| step.hash(state));
        self.iter().count().hash(state);
    }
}

impl From<Vec<usize>> for Path {
    fn from(v: Vec<usize>) -> Path {
        let mut out = Path::default();
        for v in v.into_iter() {
            out.push(v);
        }
        out
    }
}

impl From<Path> for Vec<usize> {
    fn from(val: Path) -> Self {
        val.iter().collect()
    }
}

impl Path {
    /// Returns a path with the single step `u`. This path identifies a
    /// direct subexpression of the root.
    ///
    /// ```
    /// # use minicas_core::Path;
    /// assert_eq!(Path::with_next(1), Path::from(vec![1]));
    /// ```
    pub fn with_next(u: usize) -> Self {
        let mut out = Self::default();
        out.push(u);
        out
    }

    /// Appends the step `u` to the end of the path. Changes the path to
    /// [Path::Vec] if [Path::Opt] cannot hold the step.
    ///
    /// ```
    /// # use minicas_core::Path;
    /// let mut path = Path::default();
    /// path.push(0);
    /// path.push(7);
    /// assert_eq!(path.iter().collect::<Vec<_>>(), vec![0, 7]);
    /// ```
    pub fn push(&mut self, u: usize) {
        match self {
            Self::Opt(v, cnt) => match stuffed_val_push(*v, u) {
                Some(new_v) => {
                    *v = new_v;
                    *cnt += 1;
                }
                None => {
                    let mut new_v: Vec<usize> = self.iter().collect();
                    new_v.push(u);
                    *self = Self::Vec(new_v);
                }
            },
            Self::Vec(v) => v.push(u),
        }
    }

    /// Returns an iterator over the steps of the path, from the root to the
    /// subexpression.
    ///
    /// ```
    /// # use minicas_core::{ast::Node, Path};
    /// let n: Node = "x + 2y".parse().unwrap();
    /// let path = Path::from(vec![1, 1]);
    /// assert_eq!(n.get(path.iter()), Some(&Node::var("y")));
    /// ```
    pub fn iter<'a>(&'a self) -> PathIter<'a> {
        PathIter {
            path: self,
            offset: 0,
        }
    }
}

/// An iterator over the steps of a [Path], from the root to the
/// subexpression.
pub struct PathIter<'a> {
    path: &'a Path,
    offset: usize,
}

impl Iterator for PathIter<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<Self::Item> {
        match self.path {
            Path::Opt(v, cnt) => {
                if self.offset >= *cnt {
                    None
                } else {
                    self.offset += 1;
                    let possible = v >> ((cnt - self.offset) * 4);
                    if possible == 0 {
                        None
                    } else if (possible & 0b11) == 0b11 {
                        unreachable!("stuffed_val_push never writes a step with both low bits set")
                    } else {
                        Some(((possible >> 1) & 0b11) as usize)
                    }
                }
            }
            Path::Vec(v) => {
                if self.offset >= v.len() {
                    None
                } else {
                    self.offset += 1;
                    Some(v[self.offset - 1])
                }
            }
        }
    }
}

#[inline(always)]
fn stuffed_val_full(v: &u64) -> bool {
    (v >> 60) != 0
}

#[inline(always)]
/// Returns `v` with the step `n` appended, or `None` if `v` is full or `n`
/// does not fit in the compact representation.
fn stuffed_val_push(v: u64, n: usize) -> Option<u64> {
    if stuffed_val_full(&v) || n > 3 {
        return None;
    }

    Some((v << 4) | (n << 1) as u64 | if n == 0 { 1 } else { 0 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opt() {
        let mut path = Path::default();
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![]);

        path.push(2);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![2]);
        path.push(0);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![2, 0]);
        path.push(1);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![2, 0, 1]);
        assert!(!matches!(path, Path::Vec(_)));
    }

    #[test]
    fn vec() {
        let mut path = Path::default();
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![]);

        path.push(4);
        assert!(matches!(path, Path::Vec(_)));
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![4]);
        path.push(1);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![4, 1]);
        path.push(0);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![4, 1, 0]);
    }

    #[test]
    fn vec_promote() {
        let mut path = Path::default();
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![]);

        path.push(0);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![0]);
        path.push(3);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![0, 3]);
        path.push(0);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![0, 3, 0]);
        assert!(!matches!(path, Path::Vec(_)));
        path.push(88);
        assert!(matches!(path, Path::Vec(_)));
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![0, 3, 0, 88]);
        path.push(1);
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![0, 3, 0, 88, 1]);
    }

    #[test]
    fn equal_paths_have_equal_hashes() {
        use std::collections::HashSet;

        let compact = Path::from(vec![0, 3]);
        let expanded = Path::Vec(vec![0, 3]);
        assert!(matches!(compact, Path::Opt(..)));
        assert_eq!(compact, expanded);

        let set: HashSet<Path> = [compact, expanded].into_iter().collect();
        assert_eq!(set.len(), 1);
    }

    #[test]
    fn opt_holds_sixteen_steps() {
        let mut path = Path::from(vec![3; 16]);
        assert!(matches!(path, Path::Opt(..)));
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![3; 16]);

        path.push(3);
        assert!(matches!(path, Path::Vec(_)));
        assert_eq!(path.iter().collect::<Vec<_>>(), vec![3; 17]);
    }
}

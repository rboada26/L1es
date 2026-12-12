// src/fixed_vec.rs

//! Stand-in for `Vec` in the cache's own data when checking with Kani: a fixed-size array plus a
//! length, so nothing is heap-allocated. `line.rs`, `memory.rs`, `set.rs` and `cache.rs` make
//! `Vec` (and, where used, `vec!`) mean this type under Kani; their code is otherwise unchanged.
//!
//! Why: Kani models every heap allocation as a separate byte array, with fresh unknown contents,
//! for each allocation on each path. The cache allocates on every miss (a line's bytes) and every
//! write-back, so a few operations produce thousands of such arrays and the solver drowns.
//! A fixed-size array inside the cache is one object that is updated in place.
//!
//! Capacities cover the Kani harnesses' configurations (2-byte lines, at most 4 sets and at most
//! 4 ways). Exceeding one is a failed assertion, which the checks report, not silent truncation.
//! Provides just the `Vec` operations the cache uses.

use std::ops::{Deref, DerefMut, Index, IndexMut};

use crate::cache_config::ReplacementPolicy;
use crate::line::CacheLine;
use crate::set::CacheSet;

/// Bytes per line in every Kani harness.
pub const LINE_BYTES: usize = 2;
/// Most ways per set in any Kani harness (the 4-way fully associative cache).
pub const MAX_WAYS: usize = 4;
/// Most sets in any Kani harness (the 4-set direct-mapped cache).
pub const MAX_SETS: usize = 4;

/// A placeholder value for the unused slots past `len`. Never read: indexing and iteration
/// stop at `len`.
pub trait Filler {
    fn filler() -> Self;
}

impl Filler for u8 {
    fn filler() -> Self {
        0
    }
}

impl Filler for CacheLine {
    fn filler() -> Self {
        CacheLine::new(LINE_BYTES)
    }
}

impl Filler for CacheSet {
    fn filler() -> Self {
        CacheSet::new(1, LINE_BYTES, ReplacementPolicy::LRU)
    }
}

#[derive(Clone)]
pub struct FixedVec<T, const CAP: usize> {
    items: [T; CAP],
    len: usize,
}

impl<T: Filler, const CAP: usize> FixedVec<T, CAP> {
    /// Empty, with room for `n` elements (`Vec::with_capacity`).
    pub fn with_capacity(n: usize) -> Self {
        assert!(n <= CAP, "FixedVec capacity exceeded");
        FixedVec { items: std::array::from_fn(|_| T::filler()), len: 0 }
    }

    /// `n` copies of `x` (what `vec![x; n]` means under Kani).
    pub fn from_elem(x: T, n: usize) -> Self
    where
        T: Clone,
    {
        assert!(n <= CAP, "FixedVec capacity exceeded");
        FixedVec { items: std::array::from_fn(|i| if i < n { x.clone() } else { T::filler() }), len: n }
    }

    /// A copy of `s` (for `Memory::write_line`, which stores a copy of the line it is given).
    pub fn from_slice(s: &[T]) -> Self
    where
        T: Clone,
    {
        assert!(s.len() <= CAP, "FixedVec capacity exceeded");
        FixedVec {
            items: std::array::from_fn(|i| if i < s.len() { s[i].clone() } else { T::filler() }),
            len: s.len(),
        }
    }

    pub fn push(&mut self, x: T) {
        assert!(self.len < CAP, "FixedVec capacity exceeded");
        self.items[self.len] = x;
        self.len += 1;
    }
}

impl<T, const CAP: usize> FixedVec<T, CAP> {
    pub fn len(&self) -> usize {
        self.len
    }

    /// Iterates by index rather than through a slice iterator, so no pointer arithmetic.
    pub fn iter(&self) -> Iter<'_, T, CAP> {
        Iter { v: self, i: 0 }
    }
}

impl<T, const CAP: usize> Index<usize> for FixedVec<T, CAP> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        assert!(i < self.len, "FixedVec index out of bounds");
        &self.items[i]
    }
}

impl<T, const CAP: usize> IndexMut<usize> for FixedVec<T, CAP> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        assert!(i < self.len, "FixedVec index out of bounds");
        &mut self.items[i]
    }
}

/// For passing a line's bytes where a `&[u8]` is expected (`Memory::write_line`).
impl<T, const CAP: usize> Deref for FixedVec<T, CAP> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.items[..self.len]
    }
}

impl<T, const CAP: usize> DerefMut for FixedVec<T, CAP> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.items[..self.len]
    }
}

pub struct Iter<'a, T, const CAP: usize> {
    v: &'a FixedVec<T, CAP>,
    i: usize,
}

impl<'a, T, const CAP: usize> Iterator for Iter<'a, T, CAP> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        if self.i < self.v.len {
            let item = &self.v.items[self.i];
            self.i += 1;
            Some(item)
        } else {
            None
        }
    }
}

impl<'a, T, const CAP: usize> IntoIterator for &'a FixedVec<T, CAP> {
    type Item = &'a T;
    type IntoIter = Iter<'a, T, CAP>;
    fn into_iter(self) -> Iter<'a, T, CAP> {
        self.iter()
    }
}

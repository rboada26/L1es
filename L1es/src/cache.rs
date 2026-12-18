// src/cache.rs

use vstd::prelude::*;
use crate::set::CacheSet;
use crate::line::CacheLine;
use crate::cache_config::{CacheConfig, CacheType, ReplacementPolicy};
#[cfg(verus_keep_ghost)]
use crate::set::{lru_matches, unique_valid_tags, lemma_lru_matches_frame, lemma_lru_hit, lemma_lru_fill_free, lemma_lru_fill_victim, lemma_fifo_contains, lemma_fifo_matches_frame, lemma_fifo_fill, lemma_mru_fill_victim};
use crate::paging::Policy;
#[cfg(verus_keep_ghost)]
use crate::paging::lemma_run_push;
use crate::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::memory::is_pow2;


verus! {
// the simulator only targets 64-bit hosts; lets Verus treat usize <-> u64 casts as lossless
global size_of usize == 8;

/// Cycles for a cache hit.
pub const HIT_LATENCY: u64 = 1;

pub struct Cache {
    pub sets: Vec<CacheSet>,
    pub config: CacheConfig,         // Cache configuration
    pub num_sets: usize,             // Number of cache sets
    pub associativity: usize,        // Ways per set
    pub line_size: usize,            // Bytes per line
    pub index_bits: usize,           // Bits for set index
    pub offset_bits: usize,          // Bits for byte offset within line
    pub timestamp: u64,              // Global timestamp for LRU
    pub memory: Memory,              // Backing main memory
    pub writebacks: u64,             // Dirty lines written back to memory
}

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma_pow2_adds, lemma_pow2_unfold, lemma2_to64};
#[cfg(verus_keep_ghost)]
use vstd::bits::{low_bits_mask, lemma_u64_low_bits_mask_is_mod, lemma_u64_shl_is_mul};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_mod_mod};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::EntrySpecFns;
#[cfg(verus_keep_ghost)]
use std::alloc::Allocator;


proof fn u64_or_plus(a: u64, b: u64) 
    requires a & b == 0 
    ensures a | b == (a + b) as u64
{
    assert(a | b == (a + b) as u64) by (bit_vector)
        requires a & b == 0;
}

proof fn u64_shl_disjoint(a: u64, b: u64, k: u64, n: u64) 
    
    requires {
        &&& k + n < 64
        &&& b < (1 << (64 - (k + n)) as u64)
        &&& a < (1 << n as nat)
    },
    ensures (a << k) & (b << n + k) == 0
{
    assert ((a << k) & (b << n + k) == 0) by (bit_vector)
        requires k + n < 64 && b < (1 << (64 - (k + n)) as u64) && a < (1 << n);
}


proof fn u64_shl_minus_1(k: u64) 
    requires k < 64,
    ensures (1u64 << k) - 1 >= 0
{
    // `1u64`, not `1`: an unsuffixed literal defaults to i32, so `1 << k` would be an i32 shift
    assert((1u64 << k) - 1 >= 0) by (bit_vector)
        requires k < 64;
}

/// With tags and indices that fit in their bit fields, `(tag << (o + i)) | (index << o)`
/// determines both the tag and the index.
proof fn lemma_line_address_injective(o: u64, i: u64, t1: u64, i1: u64, t2: u64, i2: u64)
    requires
        o + i < 64,
        (t1 << (o + i)) >> (o + i) == t1,
        (t2 << (o + i)) >> (o + i) == t2,
        i1 < (1u64 << i),
        i2 < (1u64 << i),
        (t1 << (o + i)) | (i1 << o) == (t2 << (o + i)) | (i2 << o),
    ensures t1 == t2 && i1 == i2,
{
    assert(t1 == t2 && i1 == i2) by (bit_vector)
        requires
            o + i < 64,
            (t1 << (o + i)) >> (o + i) == t1,
            (t2 << (o + i)) >> (o + i) == t2,
            i1 < (1u64 << i),
            i2 < (1u64 << i),
            (t1 << (o + i)) | (i1 << o) == (t2 << (o + i)) | (i2 << o);
}

/// Validity looks only at these fields of a line (not its LRU/statistics state).
pub open spec fn same_contents(a: CacheLine, b: CacheLine) -> bool {
    &&& a.valid == b.valid
    &&& a.dirty == b.dirty
    &&& a.tag == b.tag
    &&& a.data == b.data
}

impl Cache {

    // ---------------------------------------------------------------------------------
    // Address arithmetic
    // ---------------------------------------------------------------------------------

    /// `tag` fits in the tag field: shifting it into place loses no bits.
    pub open spec fn tag_fits(&self, tag: u64) -> bool {
        let s = (self.offset_bits + self.index_bits) as u64;
        (tag << s) >> s == tag
    }

    /// Base address of the line containing `a`.
    pub open spec fn base_of(&self, a: u64) -> u64 {
        (a - a % (self.line_size as u64)) as u64
    }

    /// Offset of `a` within its line.
    pub open spec fn offset_of(&self, a: u64) -> int {
        (a % (self.line_size as u64)) as int
    }

    /// Rebuild a line's base address from its tag and set index.
    pub open spec fn spec_line_address(&self, tag: u64, index: usize) -> u64 {
        (tag << (self.offset_bits + self.index_bits)) | ((index as u64) << self.offset_bits)
    }

    /// Rebuild a line's base address from its tag and set index.
    #[verifier::when_used_as_spec(spec_line_address)]
    pub fn line_address(&self, tag: u64, index: usize) -> u64
        requires self.offset_bits + self.index_bits < 64,   // both shifts stay below the u64 width
        returns self.spec_line_address(tag, index)
    {
        (tag << (self.offset_bits + self.index_bits)) | ((index as u64) << self.offset_bits)
    }

    proof fn line_address_aligned(&self, tag: u64, index: usize)
        requires self.valid(),
        ensures self.line_address(tag, index) % (self.line_size as u64) == 0
    {
        let k = self.offset_bits as u64;
        let s = (self.offset_bits + self.index_bits) as u64;
        let idx = index as u64;
        let x = self.line_address(tag, index);
        // line_size == pow2(k) == 1 << k
        lemma_pow2_strictly_increases(k as nat, 64);
        lemma2_to64();
        lemma_u64_shl_is_mul(1, k);
        assert(x == (tag << s) | (idx << k));
        // both terms are shifted left by at least k, so the low k bits are zero
        assert(x & (((1u64 << k) - 1) as u64) == 0) by (bit_vector)
            requires s < 64, k <= s, x == (tag << s) | (idx << k);
        // x & low_bits_mask(k) == x % pow2(k), and low_bits_mask(k) == pow2(k) - 1 == (1 << k) - 1
        lemma_u64_low_bits_mask_is_mod(x, k as nat);
        lemma_pow2_pos(k as nat);
        assert((1u64 << k) == pow2(k as nat));
        assert(low_bits_mask(k as nat) == (1u64 << k) - 1);
    }

    /// For tags that fit and in-range indices, `line_address` is one-to-one.
    proof fn lemma_line_address_injective_cache(&self, t1: u64, i1: usize, t2: u64, i2: usize)
        requires
            self.valid(),
            self.tag_fits(t1),
            self.tag_fits(t2),
            i1 < self.sets.len(),
            i2 < self.sets.len(),
            self.line_address(t1, i1) == self.line_address(t2, i2),
        ensures t1 == t2 && i1 == i2,
    {
        let ib = self.index_bits as u64;
        // 1 << index_bits == pow2(index_bits) == sets.len()
        lemma2_to64();
        lemma_pow2_strictly_increases(ib as nat, 64);
        lemma_u64_shl_is_mul(1, ib);
        lemma_line_address_injective(self.offset_bits as u64, ib, t1, i1 as u64, t2, i2 as u64);
    }

    // ---------------------------------------------------------------------------------
    // Lines, validity, and the current contents of memory
    // ---------------------------------------------------------------------------------

    /// The line at (`index`, `way`).
    pub open spec fn line(&self, index: usize, way: usize) -> CacheLine {
        self.sets[index as int].lines[way as int]
    }

    /// (`i`, `w`) is in range and holds a valid line.
    pub open spec fn occupied(&self, i: int, w: int) -> bool {
        &&& 0 <= i < self.sets.len()
        &&& 0 <= w < self.sets[i].lines.len()
        &&& self.sets[i].lines[w].valid
    }

    /// Base address of the memory line cached at (`i`, `w`).
    pub open spec fn cached_base(&self, i: int, w: int) -> u64 {
        self.line_address(self.sets[i].lines[w].tag, i as usize)
    }

    /// Line (`i`, `w`) is a valid, dirty copy of the memory line at `base`:
    /// for that line, the cache (not memory) holds the current bytes.
    pub open spec fn holds_dirty(&self, i: int, w: int, base: u64) -> bool {
        &&& self.occupied(i, w)
        &&& self.sets[i].lines[w].dirty
        &&& self.cached_base(i, w) == base
    }

    /// No two valid lines cache the same memory line.
    pub open spec fn unique_lines(&self) -> bool {
        forall|i1: int, w1: int, i2: int, w2: int|
            #![trigger self.occupied(i1, w1), self.occupied(i2, w2)]
            self.occupied(i1, w1) && self.occupied(i2, w2) && (i1 != i2 || w1 != w2)
            ==> self.cached_base(i1, w1) != self.cached_base(i2, w2)
    }

    /// Clean valid lines agree with memory.
    pub open spec fn transparency_invariant(&self) -> bool {
        forall |index: usize, tag: u64, way: int|
            0 <= index < self.sets.len()
            ==> 0 <= way < self.sets[index as int].lines.len()
            ==> self.sets[index as int].lines[way].is_hit(tag)
            ==> !self.sets[index as int].lines[way].dirty
            ==> self.memory@[self.line_address(tag, index)] == self.sets[index as int].lines[way].data@
    }

    pub open spec fn valid(&self) -> bool {
        &&& self.offset_bits + self.index_bits < 64
        &&& pow2(self.offset_bits as nat) == self.line_size
        // every index that fits in index_bits names a set, and nothing more
        &&& self.sets.len() == pow2(self.index_bits as nat)
        &&& forall |i: int|
            0 <= i < self.sets.len()
            ==> #[trigger] self.sets[i].valid() && self.sets[i].line_size@ == self.line_size
        &&& self.memory.valid()
        &&& self.memory.line_size == self.line_size
        // valid lines hold tags that came from an address
        &&& forall|i: int, w: int| #[trigger] self.occupied(i, w) ==> self.tag_fits(self.sets[i].lines[w].tag)
        &&& self.unique_lines()
        &&& self.transparency_invariant()
    }

    /// Current contents of the memory line at `base`: the dirty cached copy if there is one
    /// (`unique_lines` makes it unique), otherwise what memory holds.
    pub open spec fn current_line(&self, base: u64) -> Seq<u8> {
        if exists|i: int, w: int| #[trigger] self.holds_dirty(i, w, base) {
            let (i, w) = choose|i: int, w: int| #[trigger] self.holds_dirty(i, w, base);
            self.sets[i].lines[w].data@
        } else {
            self.memory@[base]
        }
    }

    /// Current contents of the byte at `a`.
    pub open spec fn current_byte(&self, a: u64) -> u8 {
        self.current_line(self.base_of(a))[self.offset_of(a)]
    }

    /// Instance of `valid()`'s per-set clause, plus the line lengths it implies.
    proof fn lemma_set_valid(&self, i: int)
        requires self.valid(), 0 <= i < self.sets.len(),
        ensures
            self.sets[i].valid(),
            self.sets[i].line_size@ == self.line_size,
            forall|w: int| 0 <= w < self.sets[i].lines.len()
                ==> #[trigger] self.sets[i].lines[w].data.len() == self.line_size,
    {}

    /// Any valid line holds the current contents of the memory line it caches.
    proof fn lemma_cached_is_current(&self, i: int, w: int)
        requires self.valid(), self.occupied(i, w),
        ensures self.sets[i].lines[w].data@ == self.current_line(self.cached_base(i, w)),
    {
        let base = self.cached_base(i, w);
        let l = self.sets[i].lines[w];
        if exists|i2: int, w2: int| #[trigger] self.holds_dirty(i2, w2, base) {
            // unique_lines: the dirty copy is this line
            let (i2, w2) = choose|i2: int, w2: int| #[trigger] self.holds_dirty(i2, w2, base);
            assert(i2 == i && w2 == w);
        } else {
            // the line is clean, so it agrees with memory (transparency_invariant)
            assert(!self.holds_dirty(i, w, base));
            assert(l.is_hit(l.tag));
            assert(self.memory@[self.line_address(l.tag, i as usize)] == l.data@);
        }
    }

    /// `self` has `old`'s geometry and memory contents, and every set is still valid
    /// with the same number of lines.
    pub open spec fn same_layout(&self, old: &Cache) -> bool {
        &&& self.offset_bits == old.offset_bits
        &&& self.index_bits == old.index_bits
        &&& self.line_size == old.line_size
        &&& self.memory.valid()
        &&& self.memory@ == old.memory@
        &&& self.memory.line_size == old.memory.line_size
        &&& self.sets.len() == old.sets.len()
        &&& forall|i: int| #![trigger self.sets[i]] 0 <= i < old.sets.len() ==> {
                &&& self.sets[i].valid()
                &&& self.sets[i].line_size == old.sets[i].line_size
                &&& self.sets[i].lines.len() == old.sets[i].lines.len()
            }
    }

    /// Changing only what validity ignores (counters, LRU state, FIFO pointers)
    /// keeps a valid cache valid.
    proof fn lemma_valid_same_lines(old: &Cache, new: &Cache)
        requires
            old.valid(),
            new.same_layout(old),
            forall|i: int, w: int| #![trigger new.sets[i].lines[w]]
                0 <= i < old.sets.len() && 0 <= w < old.sets[i].lines.len()
                ==> same_contents(new.sets[i].lines[w], old.sets[i].lines[w]),
        ensures new.valid(),
    {
        assert forall|i: int| 0 <= i < new.sets.len() implies
            #[trigger] new.sets[i].valid() && new.sets[i].line_size@ == new.line_size
        by { old.lemma_set_valid(i); }
        assert forall|i: int, w: int| #[trigger] new.occupied(i, w)
            implies new.tag_fits(new.sets[i].lines[w].tag)
        by { assert(old.occupied(i, w)); }
        assert forall|i1: int, w1: int, i2: int, w2: int|
            new.occupied(i1, w1) && new.occupied(i2, w2) && (i1 != i2 || w1 != w2)
            implies #[trigger] new.cached_base(i1, w1) != #[trigger] new.cached_base(i2, w2)
        by { assert(old.occupied(i1, w1) && old.occupied(i2, w2)); }
        assert forall|i: usize, t: u64, w: int|
            0 <= i < new.sets.len()
            && 0 <= w < new.sets[i as int].lines.len()
            && new.sets[i as int].lines[w].is_hit(t)
            && !new.sets[i as int].lines[w].dirty
            implies new.memory@[new.line_address(t, i)] == new.sets[i as int].lines[w].data@
        by {
            // instance of old's transparency_invariant
            assert(old.sets[i as int].lines[w].is_hit(t) && !old.sets[i as int].lines[w].dirty);
            assert(old.memory@[old.line_address(t, i)] == old.sets[i as int].lines[w].data@);
        }
    }

    /// Filling one line with a clean copy of memory keeps the cache valid, provided the
    /// line's tag fits and no other way of that set already holds the same tag.
    proof fn lemma_valid_after_fill(old: &Cache, new: &Cache, index: usize, way: usize)
        requires
            old.valid(),
            new.same_layout(old),
            index < old.sets.len(),
            way < old.sets[index as int].lines.len(),
            // every other line is unchanged in the bits validity depends on
            forall|i: int, w: int| #![trigger new.sets[i].lines[w]]
                0 <= i < old.sets.len() && 0 <= w < old.sets[i].lines.len() && (i != index || w != way)
                ==> same_contents(new.sets[i].lines[w], old.sets[i].lines[w]),
            // the filled line: valid, clean, a real tag, and matching memory
            new.line(index, way).valid,
            !new.line(index, way).dirty,
            old.tag_fits(new.line(index, way).tag),
            new.memory@[new.cached_base(index as int, way as int)] == new.line(index, way).data@,
            // no other way of the set already caches that tag
            forall|w: int| #![trigger old.sets[index as int].lines[w]]
                0 <= w < old.sets[index as int].lines.len() && w != way
                ==> !old.sets[index as int].lines[w].is_hit(new.line(index, way).tag),
        ensures new.valid(),
    {
        let t = new.line(index, way).tag;
        assert forall|i: int| 0 <= i < new.sets.len() implies
            #[trigger] new.sets[i].valid() && new.sets[i].line_size@ == new.line_size
        by { old.lemma_set_valid(i); }
        assert forall|i: int, w: int| #[trigger] new.occupied(i, w)
            implies new.tag_fits(new.sets[i].lines[w].tag)
        by {
            if i != index || w != way { assert(old.occupied(i, w)); }
        }
        assert forall|i1: int, w1: int, i2: int, w2: int|
            new.occupied(i1, w1) && new.occupied(i2, w2) && (i1 != i2 || w1 != w2)
            implies #[trigger] new.cached_base(i1, w1) != #[trigger] new.cached_base(i2, w2)
        by {
            let filled1 = i1 == index && w1 == way;
            let filled2 = i2 == index && w2 == way;
            if !filled1 && !filled2 {
                assert(old.occupied(i1, w1) && old.occupied(i2, w2));
            } else {
                // one side is the filled line; the other, (ip, wp), was already cached
                let (ip, wp) = if filled1 { (i2, w2) } else { (i1, w1) };
                let tp = new.sets[ip].lines[wp].tag;
                assert(old.occupied(ip, wp) && old.sets[ip].lines[wp].tag == tp);
                if new.line_address(t, index) == new.line_address(tp, ip as usize) {
                    // same set and same tag: the lookup would have hit
                    old.lemma_line_address_injective_cache(t, index, tp, ip as usize);
                    assert(old.sets[index as int].lines[wp].is_hit(t));
                }
            }
        }
        assert forall|i: usize, tg: u64, w: int|
            0 <= i < new.sets.len()
            && 0 <= w < new.sets[i as int].lines.len()
            && new.sets[i as int].lines[w].is_hit(tg)
            && !new.sets[i as int].lines[w].dirty
            implies new.memory@[new.line_address(tg, i)] == new.sets[i as int].lines[w].data@
        by {
            if i != index || w != way as int {
                assert(old.sets[i as int].lines[w].is_hit(tg) && !old.sets[i as int].lines[w].dirty);
                assert(old.memory@[old.line_address(tg, i)] == old.sets[i as int].lines[w].data@);
            }
        }
    }

    /// Every counter `get_line` bumps has room to grow.
    pub open spec fn counters_ok(&self) -> bool {
        &&& self.timestamp < u64::MAX
        &&& self.writebacks < u64::MAX
        &&& self.memory.reads < u64::MAX
        &&& self.memory.writes < u64::MAX
        &&& self.memory.latency <= u64::MAX / 2
        &&& forall|i: int| 0 <= i < self.sets.len() ==> {
                &&& #[trigger] self.sets[i].access_count < u64::MAX
                &&& self.sets[i].hit_count < u64::MAX
                &&& self.sets[i].miss_count < u64::MAX
            }
        &&& forall|i: int, w: int| 0 <= i < self.sets.len() && 0 <= w < self.sets[i].lines.len()
                ==> #[trigger] self.sets[i].lines[w].access_count < u64::MAX
    }

    /// `self` is `old` with the line at (`index`, `way`) replaced by `l`;
    /// every other line, and every other field of every set, is unchanged.
    pub open spec fn line_updated(&self, old: &Cache, index: usize, way: usize, l: CacheLine) -> bool {
        &&& self.sets.len() == old.sets.len()
        &&& forall|j: int| 0 <= j < old.sets.len() && j != index ==> #[trigger] self.sets[j] == old.sets[j]
        &&& self.sets[index as int] == (CacheSet { lines: self.sets[index as int].lines, ..old.sets[index as int] })
        &&& self.sets[index as int].lines@ == old.sets[index as int].lines@.update(way as int, l)
    }

    // ---------------------------------------------------------------------------------
    // Refinement: with LRU, each set runs the abstract LRU of `paging.rs` on its tags
    // ---------------------------------------------------------------------------------

    /// Every set uses LRU and is in step with the abstract LRU list over its history
    /// (`CacheSet::tracks_lru`), with no access time later than the clock.
    #[verifier::opaque]
    pub open spec fn lru_tracked(&self) -> bool {
        forall|i: int| #![trigger self.sets[i]] 0 <= i < self.sets.len() ==> {
            &&& self.sets[i].replacement_policy == ReplacementPolicy::LRU
            &&& self.sets[i].tracks_lru(self.timestamp)
        }
    }

    /// The policy each tracking invariant fixes (they are opaque elsewhere).
    proof fn lemma_tracked_policy(&self, i: int)
        requires 0 <= i < self.sets.len(),
        ensures
            self.lru_tracked() ==> self.sets[i].replacement_policy == ReplacementPolicy::LRU,
            self.fifo_tracked() ==> self.sets[i].replacement_policy == ReplacementPolicy::FIFO,
            self.mru_tracked() ==> self.sets[i].replacement_policy == ReplacementPolicy::MRU,
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        reveal(Cache::mru_tracked);
        assert(self.sets[i] == self.sets[i]);
    }

    /// Within a set, valid lines hold different tags (from `unique_lines`).
    proof fn lemma_unique_tags(&self, i: int)
        requires self.valid(), 0 <= i < self.sets.len(),
        ensures unique_valid_tags(self.sets[i].lines@),
    {
        assert forall|w1: int, w2: int| #![trigger self.sets[i].lines@[w1], self.sets[i].lines@[w2]]
            0 <= w1 < self.sets[i].lines@.len() && 0 <= w2 < self.sets[i].lines@.len() && w1 != w2
            && self.sets[i].lines@[w1].valid && self.sets[i].lines@[w2].valid
            implies self.sets[i].lines@[w1].tag != self.sets[i].lines@[w2].tag
        by { assert(self.occupied(i, w1) && self.occupied(i, w2)); }
    }

    /// Sets other than `index` are untouched and the clock only moved forward,
    /// so they still track LRU.
    proof fn lemma_lru_other_sets(c0: &Cache, new: &Cache, index: usize)
        requires
            c0.lru_tracked(),
            c0.timestamp <= new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
        ensures
            forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() && j != index ==> {
                &&& new.sets[j].replacement_policy == ReplacementPolicy::LRU
                &&& new.sets[j].tracks_lru(new.timestamp)
            },
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        assert forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() && j != index implies {
            &&& new.sets[j].replacement_policy == ReplacementPolicy::LRU
            &&& new.sets[j].tracks_lru(new.timestamp)
        } by {
            assert(c0.sets[j] == new.sets[j]);
            let l = c0.sets[j].lines@;
            lemma_lru_matches_frame(l, l, c0.sets[j].lru_order(), c0.timestamp, new.timestamp);
        }
    }

    /// A hit in set `index`: the set still tracks LRU (the abstract list moves the tag
    /// to the front, and the abstract LRU also hits).
    proof fn lemma_lru_tracked_hit(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.valid(),
            c0.lru_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            c0.timestamp < new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            c0.sets[index as int].lines@[way as int].is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                &&& s1.lines@ == s0.lines@.update(way as int, CacheLine {
                        last_access: new.timestamp,
                        access_count: (s0.lines@[way as int].access_count + 1) as u64,
                        ..s0.lines@[way as int]
                    })
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count + 1
                &&& s1.miss_count == s0.miss_count
                &&& s1.associativity == s0.associativity
                &&& s1.replacement_policy == s0.replacement_policy
            }),
        ensures new.lru_tracked(),
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        Cache::lemma_lru_other_sets(c0, new, index);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        c0.lemma_unique_tags(index as int);
        c0.lemma_set_valid(index as int);
        lemma_lru_hit(s0.lines@, s0.lru_order(), c0.timestamp, new.timestamp, way as int, s1.lines@[way as int]);
        lemma_run_push(Policy::LRU, s0.associativity as nat, s0.history@, tag);
        assert(s1.lru_order() == crate::set::state_step_lru(s0.lines@.len() as nat, s0.lru_order(), tag));
    }

    /// A miss in set `index`, filled into `way` (a free way if there was one, otherwise
    /// the least recently used): the set still tracks LRU, and the abstract LRU missed too.
    proof fn lemma_lru_tracked_miss(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.valid(),
            c0.lru_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            c0.timestamp < new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            forall|w: int| 0 <= w < c0.sets[index as int].lines.len()
                ==> !(#[trigger] c0.sets[index as int].lines@[w]).is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                // the victim: a free way if there is one, otherwise the least recently used
                &&& (exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid)
                        ==> !s0.lines@[way as int].valid
                &&& !(exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid)
                        ==> forall|w: int| 0 <= w < s0.lines.len()
                            ==> s0.lines@[way as int].last_access <= (#[trigger] s0.lines@[w]).last_access
                // only the victim's line changes, and it now holds `tag`, freshly used
                &&& s1.lines@ == s0.lines@.update(way as int, s1.lines@[way as int])
                &&& s1.lines@[way as int].valid
                &&& s1.lines@[way as int].tag == tag
                &&& s1.lines@[way as int].last_access == new.timestamp
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count
                &&& s1.miss_count == s0.miss_count + 1
                &&& s1.associativity == s0.associativity
                &&& s1.replacement_policy == s0.replacement_policy
            }),
        ensures new.lru_tracked(),
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        Cache::lemma_lru_other_sets(c0, new, index);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        let l0 = s0.lru_order();
        c0.lemma_unique_tags(index as int);
        c0.lemma_set_valid(index as int);
        assert(s0.tracks_lru(c0.timestamp));
        let filled = s1.lines@[way as int];
        if exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid {
            lemma_lru_fill_free(s0.lines@, l0, c0.timestamp, new.timestamp, way as int, tag, filled);
        } else {
            assert forall|w: int| 0 <= w < s0.lines@.len() implies (#[trigger] s0.lines@[w]).valid by {
                if !s0.lines@[w].valid { assert(0 <= w < s0.lines.len() && !s0.lines@[w].valid); }
            }
            lemma_lru_fill_victim(s0.lines@, l0, c0.timestamp, new.timestamp, way as int, tag, filled);
        }
        lemma_run_push(Policy::LRU, s0.associativity as nat, s0.history@, tag);
        assert(s1.lru_order() == crate::set::state_step_lru(s0.lines@.len() as nat, l0, tag));
    }

    // ---------------------------------------------------------------------------------
    // Refinement: with FIFO, each set runs the abstract FIFO of `paging.rs` on its tags
    // ---------------------------------------------------------------------------------

    /// Every set uses FIFO and is in step with the abstract FIFO list over its history
    /// (`CacheSet::tracks_fifo`).
    #[verifier::opaque]
    pub open spec fn fifo_tracked(&self) -> bool {
        forall|i: int| #![trigger self.sets[i]] 0 <= i < self.sets.len() ==> {
            &&& self.sets[i].replacement_policy == ReplacementPolicy::FIFO
            &&& self.sets[i].tracks_fifo()
        }
    }

    /// A hit in set `index`: the lines keep their valid bits and tags, the pointer
    /// doesn't move, and the abstract FIFO also hits and doesn't change.
    proof fn lemma_fifo_tracked_hit(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.fifo_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            c0.sets[index as int].lines@[way as int].is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                &&& s1.lines@ == s0.lines@.update(way as int, CacheLine {
                        last_access: s1.lines@[way as int].last_access,
                        access_count: s1.lines@[way as int].access_count,
                        ..s0.lines@[way as int]
                    })
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count + 1
                &&& s1.miss_count == s0.miss_count
                &&& s1.associativity == s0.associativity
                &&& s1.replacement_policy == s0.replacement_policy
                &&& s1.fifo_index == s0.fifo_index
            }),
        ensures new.fifo_tracked(),
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        assert(s0.tracks_fifo());
        lemma_fifo_contains(s0.lines@, s0.fifo_order(), s0.fifo_index as int, tag);
        lemma_fifo_matches_frame(s0.lines@, s1.lines@, s0.fifo_order(), s0.fifo_index as int);
        lemma_run_push(Policy::FIFO, s0.associativity as nat, s0.history@, tag);
        assert(s1.fifo_order() == s0.fifo_order());
        assert forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() implies {
            &&& new.sets[j].replacement_policy == ReplacementPolicy::FIFO
            &&& new.sets[j].tracks_fifo()
        } by {
            if j != index { assert(c0.sets[j] == new.sets[j]); }
        }
    }

    /// A miss in set `index`, filled into the way `choose_victim` picked: the set still
    /// tracks FIFO, and the abstract FIFO missed too.
    proof fn lemma_fifo_tracked_miss(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.fifo_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            forall|w: int| 0 <= w < c0.sets[index as int].lines.len()
                ==> !(#[trigger] c0.sets[index as int].lines@[w]).is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                // the victim, as `choose_victim` picks it under FIFO
                &&& (exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid) ==> {
                        &&& !s0.lines@[way as int].valid
                        &&& forall|w: int| 0 <= w < way ==> (#[trigger] s0.lines@[w]).valid
                        &&& s1.fifo_index == s0.fifo_index
                    }
                &&& !(exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid) ==> {
                        &&& way == s0.fifo_index
                        &&& s1.fifo_index == ((s0.fifo_index + 1) % s0.associativity as int) as usize
                    }
                // only the victim's line changes, and it now holds `tag`
                &&& s1.lines@ == s0.lines@.update(way as int, s1.lines@[way as int])
                &&& s1.lines@[way as int].valid
                &&& s1.lines@[way as int].tag == tag
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count
                &&& s1.miss_count == s0.miss_count + 1
                &&& s1.associativity == s0.associativity
                &&& s1.associativity == s0.lines.len()
                &&& s1.replacement_policy == s0.replacement_policy
            }),
        ensures new.fifo_tracked(),
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        assert(s0.tracks_fifo());
        lemma_fifo_fill(s0.lines@, s0.fifo_order(), s0.fifo_index as int, s1.fifo_index as int,
            way as int, tag, s1.lines@[way as int]);
        lemma_run_push(Policy::FIFO, s0.associativity as nat, s0.history@, tag);
        assert forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() implies {
            &&& new.sets[j].replacement_policy == ReplacementPolicy::FIFO
            &&& new.sets[j].tracks_fifo()
        } by {
            if j != index { assert(c0.sets[j] == new.sets[j]); }
        }
    }

    // ---------------------------------------------------------------------------------
    // Refinement: with MRU, each set runs the abstract MRU of `paging.rs` on its tags
    // ---------------------------------------------------------------------------------

    /// Every set uses MRU and is in step with the abstract MRU list over its history
    /// (`CacheSet::tracks_mru`), with no access time later than the clock.
    #[verifier::opaque]
    pub open spec fn mru_tracked(&self) -> bool {
        forall|i: int| #![trigger self.sets[i]] 0 <= i < self.sets.len() ==> {
            &&& self.sets[i].replacement_policy == ReplacementPolicy::MRU
            &&& self.sets[i].tracks_mru(self.timestamp)
        }
    }

    /// Sets other than `index` are untouched and the clock only moved forward.
    proof fn lemma_mru_other_sets(c0: &Cache, new: &Cache, index: usize)
        requires
            c0.mru_tracked(),
            c0.timestamp <= new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
        ensures
            forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() && j != index ==> {
                &&& new.sets[j].replacement_policy == ReplacementPolicy::MRU
                &&& new.sets[j].tracks_mru(new.timestamp)
            },
    {
        reveal(Cache::mru_tracked);
        assert forall|j: int| #![trigger new.sets[j]] 0 <= j < new.sets.len() && j != index implies {
            &&& new.sets[j].replacement_policy == ReplacementPolicy::MRU
            &&& new.sets[j].tracks_mru(new.timestamp)
        } by {
            assert(c0.sets[j] == new.sets[j]);
            let l = c0.sets[j].lines@;
            lemma_lru_matches_frame(l, l, c0.sets[j].mru_order(), c0.timestamp, new.timestamp);
        }
    }

    /// A hit in set `index`: MRU, like LRU, moves the tag to the front.
    proof fn lemma_mru_tracked_hit(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.valid(),
            c0.mru_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            c0.timestamp < new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            c0.sets[index as int].lines@[way as int].is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                &&& s1.lines@ == s0.lines@.update(way as int, CacheLine {
                        last_access: new.timestamp,
                        access_count: (s0.lines@[way as int].access_count + 1) as u64,
                        ..s0.lines@[way as int]
                    })
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count + 1
                &&& s1.miss_count == s0.miss_count
                &&& s1.associativity == s0.associativity
                &&& s1.replacement_policy == s0.replacement_policy
            }),
        ensures new.mru_tracked(),
    {
        reveal(Cache::mru_tracked);
        Cache::lemma_mru_other_sets(c0, new, index);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        assert(s0.tracks_mru(c0.timestamp));
        c0.lemma_unique_tags(index as int);
        c0.lemma_set_valid(index as int);
        lemma_lru_hit(s0.lines@, s0.mru_order(), c0.timestamp, new.timestamp, way as int, s1.lines@[way as int]);
        lemma_run_push(Policy::MRU, s0.associativity as nat, s0.history@, tag);
        assert(s1.mru_order() == crate::set::state_step_lru(s0.lines@.len() as nat, s0.mru_order(), tag));
    }

    /// A miss in set `index`, filled into a free way if there was one, otherwise the most
    /// recently used: the set still tracks MRU, and the abstract MRU missed too.
    proof fn lemma_mru_tracked_miss(c0: &Cache, new: &Cache, index: usize, way: usize, tag: u64)
        requires
            c0.valid(),
            c0.mru_tracked(),
            index < c0.sets.len(),
            way < c0.sets[index as int].lines.len(),
            c0.timestamp < new.timestamp,
            new.sets.len() == c0.sets.len(),
            forall|j: int| 0 <= j < c0.sets.len() && j != index ==> #[trigger] new.sets[j] == c0.sets[j],
            forall|w: int| 0 <= w < c0.sets[index as int].lines.len()
                ==> !(#[trigger] c0.sets[index as int].lines@[w]).is_hit(tag),
            ({
                let s0 = c0.sets[index as int];
                let s1 = new.sets[index as int];
                &&& (exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid)
                        ==> !s0.lines@[way as int].valid
                &&& !(exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid)
                        ==> forall|w: int| 0 <= w < s0.lines.len()
                            ==> (#[trigger] s0.lines@[w]).last_access <= s0.lines@[way as int].last_access
                &&& s1.lines@ == s0.lines@.update(way as int, s1.lines@[way as int])
                &&& s1.lines@[way as int].valid
                &&& s1.lines@[way as int].tag == tag
                &&& s1.lines@[way as int].last_access == new.timestamp
                &&& s1.history@ == s0.history@.push(tag)
                &&& s1.hit_count == s0.hit_count
                &&& s1.miss_count == s0.miss_count + 1
                &&& s1.associativity == s0.associativity
                &&& s1.replacement_policy == s0.replacement_policy
            }),
        ensures new.mru_tracked(),
    {
        reveal(Cache::mru_tracked);
        Cache::lemma_mru_other_sets(c0, new, index);
        let s0 = c0.sets[index as int];
        let s1 = new.sets[index as int];
        let l0 = s0.mru_order();
        c0.lemma_unique_tags(index as int);
        c0.lemma_set_valid(index as int);
        assert(s0.tracks_mru(c0.timestamp));
        let filled = s1.lines@[way as int];
        if exists|w: int| 0 <= w < s0.lines.len() && !(#[trigger] s0.lines@[w]).valid {
            lemma_lru_fill_free(s0.lines@, l0, c0.timestamp, new.timestamp, way as int, tag, filled);
            assert(crate::set::state_step_mru(s0.lines@.len() as nat, l0, tag) == seq![tag] + l0);
        } else {
            assert forall|w: int| 0 <= w < s0.lines@.len() implies (#[trigger] s0.lines@[w]).valid by {
                if !s0.lines@[w].valid { assert(0 <= w < s0.lines.len() && !s0.lines@[w].valid); }
            }
            lemma_mru_fill_victim(s0.lines@, l0, c0.timestamp, new.timestamp, way as int, tag, filled);
        }
        lemma_run_push(Policy::MRU, s0.associativity as nat, s0.history@, tag);
        assert(s1.mru_order() == crate::set::state_step_mru(s0.lines@.len() as nat, l0, tag));
    }

    /// Goal 2 on the simulator: in a cache running MRU, if the tags looked up in a set form
    /// a looping scan, the set has missed exactly as often as OPT (Belady) would have.
    pub proof fn lemma_set_mru_is_opt_on_loop(&self, i: int, n: nat, s: Seq<Set<u64>>)
        requires
            self.mru_tracked(),
            0 <= i < self.sets.len(),
            self.sets[i].associativity >= 1,
            crate::paging::is_loop_scan(self.sets[i].history@, n),
            crate::paging::is_opt_schedule(s, self.sets[i].history@, self.sets[i].associativity as nat),
        ensures
            self.sets[i].miss_count == crate::paging::loads(s),
    {
        reveal(Cache::mru_tracked);
        assert(self.sets[i] == self.sets[i]);
        crate::paging::mru_is_opt_on_loop(self.sets[i].history@, n, self.sets[i].associativity as nat, s);
    }

    /// Goal 3 on the simulator: in a cache running LRU or FIFO, a set with `k` ways has
    /// missed at most `k/(k−h+1)` times as often as any algorithm with `h <= k` slots
    /// (OPT included) would have on the same tags, plus `k`. Multiplied out.
    pub proof fn lemma_set_misses_competitive(&self, i: int, h: nat, s: Seq<Set<u64>>)
        requires
            self.lru_tracked() || self.fifo_tracked(),
            0 <= i < self.sets.len(),
            1 <= h <= self.sets[i].associativity,
            crate::paging::is_schedule(s, self.sets[i].history@, h),
        ensures ({
            let k = self.sets[i].associativity as nat;
            (k - h + 1) * self.sets[i].miss_count <= k * crate::paging::loads(s) + k * (k - h + 1)
        }),
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        let k = self.sets[i].associativity as nat;
        crate::paging::fifo_lru_same_bound(k, h, self.sets[i].history@, s);
        assert(self.sets[i] == self.sets[i]);
    }

    /// Goal 1 on the simulator: in a cache running LRU, a set with `2h` ways has missed
    /// at most twice as often as any algorithm with `h` slots (OPT included) would have on
    /// the same tags, plus `2h`. `miss_count` is the simulator's own counter.
    pub proof fn lemma_set_misses_2_competitive(&self, i: int, h: nat, s: Seq<Set<u64>>)
        requires
            self.lru_tracked() || self.fifo_tracked(),
            0 <= i < self.sets.len(),
            h >= 1,
            self.sets[i].associativity == 2 * h,
            crate::paging::is_schedule(s, self.sets[i].history@, h),
        ensures
            self.sets[i].miss_count <= 2 * crate::paging::loads(s) + 2 * h,
    {
        reveal(Cache::lru_tracked);
        reveal(Cache::fifo_tracked);
        assert(self.sets[i] == self.sets[i]);
        if self.lru_tracked() {
            crate::paging::lru_2_competitive(h, self.sets[i].history@, s);
        } else {
            crate::paging::fifo_2_competitive(h, self.sets[i].history@, s);
        }
    }

    // ---------------------------------------------------------------------------------
    // Operations
    // ---------------------------------------------------------------------------------

    /// Decompose address into (tag, index, offset)
    fn decompose_address(&self, address: u64) -> (res: (u64, usize, usize))
        requires self.valid()
        ensures {
            let (tag, index, offset) = res;
            &&& address == self.line_address(tag, index) | (offset as u64)
            &&& index < self.sets.len()
            &&& self.tag_fits(tag)
            // (tag, index) names the line containing `address`
            &&& self.line_address(tag, index) == self.base_of(address)
            &&& offset == self.offset_of(address)
        },
    {

        proof {
            u64_shl_minus_1(self.offset_bits as u64);
            u64_shl_minus_1(self.index_bits as u64);
        }
        let offset = (address & ((1 << self.offset_bits) - 1)) as usize;

        let index = if self.index_bits > 0 {
            ((address >> self.offset_bits) & ((1 << self.index_bits) - 1)) as usize
        } else {
            0 // Fully associative cache
        };

        let tag = address >> (self.offset_bits + self.index_bits);
        proof {
            let o = self.offset_bits as u64;
            let i = self.index_bits as u64;
            // u64 copies of the fields: bit_vector only knows what its `requires` tells it
            let idx = index as u64;
            let off = offset as u64;
            if i > 0 {
                assert(idx == (address >> o) & (((1u64 << i) - 1) as u64));
            } else {
                assert(idx == 0);
            }
            assert(off == address & (((1u64 << o) - 1) as u64));
            assert(tag == address >> (o + i));
            assert(address == (tag << (o + i)) | (idx << o) | off) by (bit_vector)
                requires
                    o + i < 64,
                    tag == address >> (o + i),
                    i == 0 ==> idx == 0,
                    i > 0 ==> idx == (address >> o) & (((1u64 << i) - 1) as u64),
                    off == address & (((1u64 << o) - 1) as u64);
            let la = (tag << (o + i)) | (idx << o);
            // index fits in i bits, tag fits in the tag field, and la == address - off (no underflow)
            assert(idx < (1u64 << i) && (tag << (o + i)) >> (o + i) == tag
                && off <= address && ((address - off) as u64) == la) by (bit_vector)
                requires
                    o + i < 64,
                    tag == address >> (o + i),
                    i == 0 ==> idx == 0,
                    i > 0 ==> idx == (address >> o) & (((1u64 << i) - 1) as u64),
                    off == address & (((1u64 << o) - 1) as u64),
                    la == (tag << (o + i)) | (idx << o);
            // 1 << i == pow2(i) == sets.len(), and 1 << o == pow2(o) == line_size
            lemma2_to64();
            lemma_pow2_strictly_increases(i as nat, 64);
            lemma_pow2_strictly_increases(o as nat, 64);
            lemma_u64_shl_is_mul(1, i);
            lemma_u64_shl_is_mul(1, o);
            // off == address % line_size
            lemma_u64_low_bits_mask_is_mod(address, o as nat);
            lemma_pow2_pos(o as nat);
            assert(low_bits_mask(o as nat) == (1u64 << o) - 1);
            assert(index < self.sets.len());
            assert(self.tag_fits(tag));
            assert(off == address % (self.line_size as u64));
            assert(la == self.base_of(address));
            assert(la == self.line_address(tag, index));
        }

        (tag, index, offset)
    }

    /// Write a line back to memory if it is valid and dirty. Returns true if it did.
    #[verifier::spinoff_prover]
    fn write_back_if_dirty(&mut self, index: usize, way: usize) -> (res: bool)
        requires {
            &&& old(self).valid()
            &&& old(self).writebacks < u64::MAX
            &&& old(self).memory.writes < u64::MAX
            &&& index < old(self).sets.len()
            &&& way < old(self).sets[index as int].lines.len()
        },
        ensures {
            let line = old(self).line(index, way);
            &&& final(self).valid()
            &&& res == (line.valid && line.dirty)
            &&& if res {
                // memory gets the line's data, the line becomes clean, writebacks goes up
                &&& final(self).memory.wrote_line(&old(self).memory, old(self).line_address(line.tag, index), line.data@)
                &&& final(self).line_updated(old(self), index, way, CacheLine { dirty: false, ..line })
                &&& *final(self) == (Cache {
                        sets: final(self).sets,
                        memory: final(self).memory,
                        writebacks: (old(self).writebacks + 1) as u64,
                        ..*old(self)
                    })
            } else {
                *final(self) == *old(self)
            }
        },
    {
        let ghost old_c = *self;
        let line = &self.sets[index].lines[way];
        if !(line.valid && line.dirty) {
            return false;
        }
        let base = self.line_address(line.tag, index);
        proof {
            // write_line needs an aligned base and a full line of data
            self.line_address_aligned(line.tag, index);
            self.lemma_set_valid(index as int);
            assert(line.data.len() == self.line_size);
        }
        self.memory.write_line(base, &line.data);
        self.sets[index].lines[way].dirty = false;
        self.writebacks += 1;
        proof {
            let new_line = self.sets[index as int].lines[way as int];
            assert(self.sets[index as int].lines@ =~= old_c.sets[index as int].lines@.update(way as int, new_line));
            // every set is still valid: only one dirty bit changed
            assert forall|i: int| 0 <= i < self.sets.len() implies
                #[trigger] self.sets[i].valid() && self.sets[i].line_size@ == self.line_size
            by {
                old_c.lemma_set_valid(i);
                if i == index as int {
                    assert forall|w: int| 0 <= w < self.sets[i].lines.len() implies
                        #[trigger] self.sets[i].lines[w].data.len() == self.sets[i].line_size@
                    by { assert(old_c.sets[i].lines[w].data.len() == old_c.line_size); }
                }
            }
            // tags and valid bits are unchanged, so tag_fits and uniqueness carry over
            assert forall|i: int, w: int| #[trigger] self.occupied(i, w)
                implies self.tag_fits(self.sets[i].lines[w].tag)
            by { assert(old_c.occupied(i, w)); }
            assert forall|i1: int, w1: int, i2: int, w2: int|
                self.occupied(i1, w1) && self.occupied(i2, w2) && (i1 != i2 || w1 != w2)
                implies #[trigger] self.cached_base(i1, w1) != #[trigger] self.cached_base(i2, w2)
            by { assert(old_c.occupied(i1, w1) && old_c.occupied(i2, w2)); }
            // transparency: the written line now matches memory; every other clean line
            // caches a different address (unique_lines), where memory is unchanged
            assert forall|i: usize, t: u64, w: int|
                0 <= i < self.sets.len()
                && 0 <= w < self.sets[i as int].lines.len()
                && self.sets[i as int].lines[w].is_hit(t)
                && !self.sets[i as int].lines[w].dirty
                implies self.memory@[self.line_address(t, i)] == self.sets[i as int].lines[w].data@
            by {
                if i != index || w != way as int {
                    assert(old_c.occupied(i as int, w) && old_c.occupied(index as int, way as int));
                    assert(old_c.cached_base(i as int, w) != base);
                }
            }
        }
        true
    }

    /// Ensure the line containing `address` is cached.
    /// Returns (set_index, way, hit, cycles).
    fn get_line(&mut self, address: u64) -> (res: (usize, usize, bool, u64))
        requires
            old(self).valid(),
            old(self).counters_ok(),
        ensures ({
            let (set, way, hit, cycles) = res;
            let line = final(self).line(set, way);
            let base = old(self).base_of(address);
            &&& final(self).valid()
            &&& final(self).line_size == old(self).line_size
            // (set, way) now holds the line containing `address`, with its current contents
            &&& final(self).occupied(set as int, way as int)
            &&& final(self).cached_base(set as int, way as int) == base
            &&& line.data@ == old(self).current_line(base)
            // a hit means the line was already cached in that set
            &&& hit == exists|w: int| 0 <= w < old(self).sets[set as int].lines.len()
                    && #[trigger] old(self).sets[set as int].lines[w].is_hit(line.tag)
            // hits cost HIT_LATENCY; misses cost one memory access, two if a dirty victim was written back
            &&& hit ==> cycles == HIT_LATENCY
            &&& !hit ==> (cycles == old(self).memory.latency || cycles == 2 * old(self).memory.latency)
            // only set `set` changes; its history records the line's tag; the clock ticks once
            &&& final(self).sets.len() == old(self).sets.len()
            &&& forall|j: int| 0 <= j < old(self).sets.len() && j != set
                    ==> #[trigger] final(self).sets[j] == old(self).sets[j]
            &&& final(self).sets[set as int].history@ == old(self).sets[set as int].history@.push(line.tag)
            &&& final(self).timestamp == old(self).timestamp + 1
            // with LRU everywhere, every set stays in step with the abstract LRU
            &&& old(self).lru_tracked() ==> final(self).lru_tracked()
            // with FIFO everywhere, every set stays in step with the abstract FIFO
            &&& old(self).fifo_tracked() ==> final(self).fifo_tracked()
            // with MRU everywhere, every set stays in step with the abstract MRU
            &&& old(self).mru_tracked() ==> final(self).mru_tracked()
        }),
    {
        let ghost c0 = *self;
        self.timestamp += 1;
        proof { Cache::lemma_valid_same_lines(&c0, self); }
        let (tag, index, _offset) = self.decompose_address(address);
        let ghost c1 = *self;
        proof { c1.lemma_set_valid(index as int); }   // lookup needs the set to be valid

        if let Some(way) = self.sets[index].lookup(tag, self.timestamp) {
            proof {
                Cache::lemma_valid_same_lines(&c1, self);
                // the hit line already held the current contents; lookup only touched LRU state
                assert(c0.sets[index as int].lines[way as int].is_hit(tag));
                c0.lemma_cached_is_current(index as int, way as int);
                assert forall|j: int| 0 <= j < c0.sets.len() && j != index
                    implies #[trigger] self.sets[j] == c0.sets[j] by {}
                if c0.lru_tracked() {
                    Cache::lemma_lru_tracked_hit(&c0, self, index, way, tag);
                }
                if c0.fifo_tracked() {
                    Cache::lemma_fifo_tracked_hit(&c0, self, index, way, tag);
                }
                if c0.mru_tracked() {
                    Cache::lemma_mru_tracked_hit(&c0, self, index, way, tag);
                }
            }
            return (index, way, true, HIT_LATENCY);
        }
        let ghost c2 = *self;
        proof { Cache::lemma_valid_same_lines(&c1, &c2); }

        // Miss: evict (writing back if dirty), then fill from memory.
        let way = self.sets[index].choose_victim();
        let ghost c3 = *self;
        proof { Cache::lemma_valid_same_lines(&c2, &c3); }

        let mut cycles = self.memory.latency;
        let wrote = self.write_back_if_dirty(index, way);
        if wrote {
            cycles += self.memory.latency;
        }
        let ghost c4 = *self;

        let base = self.memory.line_base(address);
        let data = self.memory.read_line(base);
        let ghost c5 = *self;
        proof {
            // read_line only bumps the read counter
            assert(c5.memory@ =~= c4.memory@);
            Cache::lemma_valid_same_lines(&c4, &c5);
            // fill's preconditions: a full line of data, and room in the line's counter
            c5.lemma_set_valid(index as int);
            assert(data@.len() == c5.line_size);
            assert(c5.line(index, way).access_count == c0.line(index, way).access_count);
        }
        self.sets[index].lines[way].fill(tag, data, self.timestamp);
        proof {
            // lines other than the victim are the same as before the lookup, which missed
            assert forall|w: int| 0 <= w < c5.sets[index as int].lines.len() && w != way implies
                #[trigger] c5.sets[index as int].lines[w] == c1.sets[index as int].lines[w]
            by {}
            assert(self.line_address(tag, index) == base);
            Cache::lemma_valid_after_fill(&c5, self, index, way);

            // no dirty copy of `base` existed: it would sit in set `index` with tag `tag`,
            // and the lookup missed
            assert forall|i: int, w: int| !#[trigger] c0.holds_dirty(i, w, base) by {
                if c0.holds_dirty(i, w, base) {
                    c0.lemma_line_address_injective_cache(c0.sets[i].lines[w].tag, i as usize, tag, index);
                    assert(c1.sets[index as int].lines[w].is_hit(tag));
                }
            }
            // the victim's write-back (if any) went to a different address, so the fill read
            // what memory held at `base`
            if wrote {
                let vt = c3.sets[index as int].lines[way as int].tag;
                assert(c3.sets[index as int].lines[way as int] == c1.sets[index as int].lines[way as int]);
                assert(c0.occupied(index as int, way as int));
                if c3.line_address(vt, index) == base {
                    c0.lemma_line_address_injective_cache(vt, index, tag, index);
                    assert(c1.sets[index as int].lines[way as int].is_hit(tag));
                }
                assert(c4.memory@[base] == c3.memory@[base]);
            }
            assert(c3.memory@ == c0.memory@);

            // bookkeeping for the LRU refinement
            assert forall|j: int| 0 <= j < c0.sets.len() && j != index
                implies #[trigger] self.sets[j] == c0.sets[j] by {
                assert(c4.sets[j] == c3.sets[j]);
            }
            let s0 = c0.sets[index as int];
            let s1 = self.sets[index as int];
            assert(s1.lines@ =~= s0.lines@.update(way as int, s1.lines@[way as int]));
            assert(s1.history@ == s0.history@.push(tag));
            assert(s1.hit_count == s0.hit_count && s1.miss_count == s0.miss_count + 1);
            assert(s1.associativity == s0.associativity && s1.replacement_policy == s0.replacement_policy);
            c0.lemma_tracked_policy(index as int);
            if c0.lru_tracked() {
                assert(c2.sets[index as int].replacement_policy == ReplacementPolicy::LRU);
                assert(c2.sets[index as int].lines@ == s0.lines@);
                Cache::lemma_lru_tracked_miss(&c0, self, index, way, tag);
            }
            if c0.fifo_tracked() {
                assert(c2.sets[index as int].replacement_policy == ReplacementPolicy::FIFO);
                assert(c2.sets[index as int].lines@ == s0.lines@);
                assert(c2.sets[index as int].fifo_index == s0.fifo_index);
                assert(s1.fifo_index == c3.sets[index as int].fifo_index);
                c0.lemma_set_valid(index as int);
                Cache::lemma_fifo_tracked_miss(&c0, self, index, way, tag);
            }
            if c0.mru_tracked() {
                assert(c2.sets[index as int].replacement_policy == ReplacementPolicy::MRU);
                assert(c2.sets[index as int].lines@ == s0.lines@);
                Cache::lemma_mru_tracked_miss(&c0, self, index, way, tag);
            }
        }
        (index, way, false, cycles)
    }

    /// Read one byte - returns (value, access_time_cycles).
    /// The value is the byte's current contents: from the dirty cached copy of its line if
    /// there is one, otherwise straight from memory.
    pub fn read(&mut self, address: u64) -> (res: (u8, u64))
        requires
            old(self).valid(),
            old(self).counters_ok(),
        ensures
            final(self).valid(),
            res.0 == old(self).current_byte(address),
            // one set records the tag of the line containing `address`; the rest are untouched
            exists|i: int, t: u64| #![trigger final(self).sets[i], old(self).sets[i].history@.push(t)] {
                &&& 0 <= i < old(self).sets.len()
                &&& final(self).line_address(t, i as usize) == old(self).base_of(address)
                &&& final(self).sets[i].history@ == old(self).sets[i].history@.push(t)
                &&& forall|j: int| 0 <= j < old(self).sets.len() && j != i
                        ==> #[trigger] final(self).sets[j] == old(self).sets[j]
            },
            // with LRU everywhere, every set stays in step with the abstract LRU
            old(self).lru_tracked() ==> final(self).lru_tracked(),
            // with FIFO everywhere, every set stays in step with the abstract FIFO
            old(self).fifo_tracked() ==> final(self).fifo_tracked(),
            // with MRU everywhere, every set stays in step with the abstract MRU
            old(self).mru_tracked() ==> final(self).mru_tracked(),
    {
        let (set, way, _hit, cycles) = self.get_line(address);
        let (_, _, offset) = self.decompose_address(address);
        proof {
            // offset == address % line_size < line_size == data.len()
            lemma_pow2_pos(self.offset_bits as nat);
            self.lemma_set_valid(set as int);
            assert(self.line(set, way).data.len() == self.line_size);
            let t = self.line(set, way).tag;
            assert(self.line_address(t, set) == self.cached_base(set as int, way as int));
            assert(self.sets[set as int] == self.sets[set as int]);
        }
        (self.sets[set].lines[way].data[offset], cycles)
    }

    // ---------------------------------------------------------------------------------
    // Construction
    // ---------------------------------------------------------------------------------

    /// The exponent of a power of two: `pow2(k) == n`.
    fn exact_log2(n: usize) -> (k: usize)
        requires is_pow2(n),
        ensures k < 64, pow2(k as nat) == n,
    {
        let mut k: usize = 0;
        let mut p: usize = 1;
        proof {
            lemma2_to64();
            let j = choose|j: nat| #[trigger] pow2(j) == n as int;
            lemma_pow2_pos(j);
        }
        while p < n
            invariant
                is_pow2(n),
                p == pow2(k as nat),
                1 <= p <= n,
                k < 64,
            decreases n - p,
        {
            proof {
                let j = choose|j: nat| #[trigger] pow2(j) == n as int;
                // 2^k < n == 2^j, so k < j, so 2^(k+1) <= 2^j == n
                if j <= k as nat {
                    if j < k as nat { lemma_pow2_strictly_increases(j, k as nat); }
                }
                if ((k + 1) as nat) < j { lemma_pow2_strictly_increases((k + 1) as nat, j); }
                lemma_pow2_unfold((k + 1) as nat);
                // 2^(k+1) <= n < 2^64, so k + 1 < 64
                lemma2_to64();
                if k + 1 > 64 { lemma_pow2_strictly_increases(64, (k + 1) as nat); }
            }
            p = p * 2;
            k = k + 1;
        }
        k
    }

    /// An empty cache of `num_sets` sets, each with `associativity` lines of `line_size` bytes.
    /// `None` unless both sizes are powers of two, there is at least one way, and
    /// `num_sets * line_size` fits in a `usize` (so the tag field is not empty).
    pub fn try_empty(config: CacheConfig, num_sets: usize, associativity: usize, line_size: usize)
        -> (res: Option<Cache>)
        ensures
            res is Some <==> {
                &&& is_pow2(num_sets)
                &&& is_pow2(line_size)
                &&& associativity > 0
                &&& num_sets * line_size <= usize::MAX
            },
            res matches Some(c) ==> {
                &&& c.valid()
                &&& c.num_sets == num_sets
                &&& c.associativity == associativity
                &&& c.line_size == line_size
                &&& c.timestamp == 0
                &&& c.sets.len() == num_sets
                &&& forall|i: int| 0 <= i < c.sets.len() ==> #[trigger] c.sets[i].lines.len() == associativity
                // nothing is cached yet
                &&& forall|i: int, w: int| !#[trigger] c.occupied(i, w)
                // every set starts in step with the abstract policy it uses
                &&& config.replacement_policy == ReplacementPolicy::LRU ==> c.lru_tracked()
                &&& config.replacement_policy == ReplacementPolicy::FIFO ==> c.fifo_tracked()
                &&& config.replacement_policy == ReplacementPolicy::MRU ==> c.mru_tracked()
            },
    {
        if !num_sets.is_power_of_two() || !line_size.is_power_of_two() || associativity == 0 {
            return None;
        }
        if num_sets.checked_mul(line_size).is_none() {
            return None;
        }
        let index_bits = Self::exact_log2(num_sets);
        let offset_bits = Self::exact_log2(line_size);
        proof {
            // 2^(o+i) == line_size * num_sets <= usize::MAX < 2^64, so o + i < 64
            let e = (offset_bits + index_bits) as nat;
            lemma_pow2_adds(offset_bits as nat, index_bits as nat);
            assert(pow2(e) == line_size * num_sets);
            assert(line_size * num_sets == num_sets * line_size) by (nonlinear_arith);
            assert(num_sets * line_size <= usize::MAX);
            lemma2_to64();
            if e >= 64 {
                if e > 64 { lemma_pow2_strictly_increases(64, e); }
                assert(pow2(e) >= pow2(64));
                assert(false);
            }
            assert(offset_bits + index_bits < 64);
        }

        let policy = config.replacement_policy;
        let mut sets: Vec<CacheSet> = Vec::with_capacity(num_sets);
        for k in 0..num_sets
            invariant
                sets.len() == k,
                associativity > 0,
                forall|i: int| #![trigger sets@[i]] 0 <= i < k ==> {
                    &&& sets@[i].valid()
                    &&& sets@[i].line_size@ == line_size
                    &&& sets@[i].lines.len() == associativity
                    &&& sets@[i].replacement_policy == policy
                    &&& sets@[i].tracks_lru(0)
                    &&& sets@[i].tracks_fifo()
                    &&& sets@[i].tracks_mru(0)
                    &&& forall|w: int| 0 <= w < sets@[i].lines.len() ==> !(#[trigger] sets@[i].lines@[w]).valid
                },
        {
            let s = CacheSet::new(associativity, line_size, policy);
            proof {
                assert forall|w: int| 0 <= w < s.lines.len() implies !(#[trigger] s.lines@[w]).valid by {
                    assert(s.lines@[w].new_cache_line(line_size));
                }
            }
            sets.push(s);
        }

        let c = Cache {
            sets,
            config,
            num_sets,
            associativity,
            line_size,
            index_bits,
            offset_bits,
            timestamp: 0,
            memory: Memory::new(line_size),
            writebacks: 0,
        };
        proof {
            assert forall|i: int, w: int| !#[trigger] c.occupied(i, w) by {
                if 0 <= i < c.sets.len() && 0 <= w < c.sets[i].lines.len() {
                    assert(!c.sets[i].lines@[w].valid);
                }
            }
            assert forall|i: int| 0 <= i < c.sets.len()
                implies #[trigger] c.sets[i].valid() && c.sets[i].line_size@ == c.line_size
            by { assert(c.sets@[i] == c.sets[i]); }
            assert forall |index: usize, tag: u64, way: int|
                0 <= index < c.sets.len()
                && 0 <= way < c.sets[index as int].lines.len()
                && c.sets[index as int].lines[way].is_hit(tag)
                implies !c.sets[index as int].lines[way].dirty
                    && c.memory@[c.line_address(tag, index)] == c.sets[index as int].lines[way].data@
            by { assert(!c.occupied(index as int, way)); }
            assert forall|i: int| 0 <= i < c.sets.len() implies #[trigger] c.sets[i].lines.len() == associativity
            by { assert(c.sets@[i] == c.sets[i]); }
            if policy == ReplacementPolicy::LRU {
                reveal(Cache::lru_tracked);
                assert forall|i: int| #![trigger c.sets[i]] 0 <= i < c.sets.len()
                    implies c.sets[i].replacement_policy == ReplacementPolicy::LRU && c.sets[i].tracks_lru(c.timestamp)
                by { assert(c.sets@[i] == c.sets[i]); }
                assert(c.lru_tracked());
            }
            if policy == ReplacementPolicy::FIFO {
                reveal(Cache::fifo_tracked);
                assert forall|i: int| #![trigger c.sets[i]] 0 <= i < c.sets.len()
                    implies c.sets[i].replacement_policy == ReplacementPolicy::FIFO && c.sets[i].tracks_fifo()
                by { assert(c.sets@[i] == c.sets[i]); }
                assert(c.fifo_tracked());
            }
            if policy == ReplacementPolicy::MRU {
                reveal(Cache::mru_tracked);
                assert forall|i: int| #![trigger c.sets[i]] 0 <= i < c.sets.len()
                    implies c.sets[i].replacement_policy == ReplacementPolicy::MRU && c.sets[i].tracks_mru(c.timestamp)
                by { assert(c.sets@[i] == c.sets[i]); }
                assert(c.mru_tracked());
            }
        }
        Some(c)
    }

}

}

impl Cache {
    /// Create a new cache from configuration.
    ///
    /// Panics unless the number of sets and the line size are powers of two and there is
    /// at least one way. Outside Kani this goes through the verified `try_empty`, whose
    /// result satisfies `valid()` (the precondition of every verified operation).
    #[cfg(not(kani))]
    pub fn from_config(config: CacheConfig) -> Self {
        let num_sets = config.num_sets();
        let associativity = config.associativity();
        let line_size = config.line_size;
        Cache::try_empty(config, num_sets, associativity, line_size).expect(
            "cache geometry: sets and line size must be powers of two, with at least one way",
        )
    }

    /// Kani's version of `from_config`: same result for power-of-two sizes, but written
    /// without `try_empty`'s loops so the per-loop unwinding bounds in `kani/` still apply.
    #[cfg(kani)]
    pub fn from_config(config: CacheConfig) -> Self {
        let num_sets = config.num_sets();
        let associativity = config.associativity();
        let line_size = config.line_size;
        
        let mut sets = Vec::with_capacity(num_sets);
        for _ in 0..num_sets {
            sets.push(CacheSet::new(associativity, line_size, config.replacement_policy));
        }
        
        // Sizes are powers of two, so trailing_zeros is the exact log2 (Kani's model of
        // f64::log2 is approximate and would explore geometries the real code never has).
        let index_bits = num_sets.trailing_zeros() as usize;
        let offset_bits = line_size.trailing_zeros() as usize;
        
        Cache {
            sets,
            config,
            num_sets,
            associativity,
            line_size,
            index_bits,
            offset_bits,
            timestamp: 0,
            memory: Memory::new(line_size),
            writebacks: 0,
        }
    }
    
    /// Create a new cache with given parameters (legacy interface)
    pub fn new(num_sets: usize, associativity: usize, line_size: usize) -> Self {
        let total_size = num_sets * associativity * line_size;
        let config = CacheConfig::set_associative(
            total_size, 
            line_size, 
            associativity, 
            crate::cache_config::ReplacementPolicy::LRU
        );
        Self::from_config(config)
    }
    
    /// Access cache at given address - returns (hit, access_time_cycles).
    /// Legacy interface: behaves as a read whose value is discarded.
    pub fn access(&mut self, address: u64) -> (bool, u64) {
        let (_set, _way, hit, cycles) = self.get_line(address);
        (hit, cycles)
    }

    /// Write one byte (write-back, write-allocate) - returns access_time_cycles
    pub fn write(&mut self, address: u64, value: u8) -> u64 {
        let (set, way, _hit, cycles) = self.get_line(address);
        let (_, _, offset) = self.decompose_address(address);
        let line = &mut self.sets[set].lines[way];
        line.data[offset] = value;
        line.dirty = true;
        cycles
    }

    /// Flush specific address (for Flush+Reload attacks), like clflush:
    /// writes the line back if dirty, then invalidates it.
    /// Returns true if the line was cached.
    pub fn flush(&mut self, address: u64) -> bool {
        let (tag, index, _offset) = self.decompose_address(address);
        match self.sets[index].find(tag) {
            Some(way) => {
                self.write_back_if_dirty(index, way);
                self.sets[index].lines[way].invalidate();
                true
            }
            None => false,
        }
    }

    /// Write bytes into memory without timing (initial state, e.g. a secret).
    /// Any cached copies of the affected lines are updated too, so the
    /// cache never holds stale data.
    pub fn preload(&mut self, address: u64, bytes: &[u8]) {
        self.memory.load(address, bytes);
        for (i, &b) in bytes.iter().enumerate() {
            let a = address + i as u64;
            let (tag, index, offset) = self.decompose_address(a);
            if let Some(way) = self.sets[index].find(tag) {
                self.sets[index].lines[way].data[offset] = b;
            }
        }
    }

    /// Read one byte as the program would see it (cache first, then memory),
    /// without timing, statistics, or changing cache state.
    pub fn peek(&self, address: u64) -> u8 {
        let (tag, index, offset) = self.decompose_address(address);
        match self.sets[index].find(tag) {
            Some(way) => self.sets[index].lines[way].data[offset],
            None => self.memory.peek(address),
        }
    }
    
    /// Get overall cache statistics
    pub fn stats(&self) -> CacheStats {
        let mut total_accesses = 0;
        let mut total_hits = 0;
        
        for set in &self.sets {
            total_accesses += set.access_count;
            total_hits += set.hit_count;
        }
        
        CacheStats {
            total_accesses,
            total_hits,
            total_misses: total_accesses - total_hits,
            hit_rate: if total_accesses == 0 { 0.0 } else { total_hits as f64 / total_accesses as f64 },
            config_name: self.config.name.clone(),
        }
    }
    
    /// Get detailed statistics per set
    pub fn detailed_stats(&self) -> std::vec::Vec<SetStats> {
        self.sets.iter().enumerate().map(|(i, set)| {
            SetStats {
                set_index: i,
                accesses: set.access_count,
                hits: set.hit_count,
                misses: set.miss_count,
                hit_rate: set.hit_rate(),
                valid_lines: set.valid_lines(),
            }
        }).collect()
    }
}

#[derive(Debug, Clone)]
pub struct CacheStats {
    pub total_accesses: u64,
    pub total_hits: u64,
    pub total_misses: u64,
    pub hit_rate: f64,
    pub config_name: String,
}

#[derive(Debug)]
pub struct SetStats {
    pub set_index: usize,
    pub accesses: u64,
    pub hits: u64,
    pub misses: u64,
    pub hit_rate: f64,
    pub valid_lines: usize,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache_config::ReplacementPolicy;
    use crate::memory::DEFAULT_MEMORY_LATENCY as MEM;

    // 4 sets x 2 ways x 16-byte lines. Addresses 0, 64, 128, ... all map to set 0.
    fn small() -> Cache {
        Cache::new(4, 2, 16)
    }
    const SET_STRIDE: u64 = 64;

    #[test]
    fn unwritten_memory_reads_zero_miss_then_hit() {
        let mut c = small();
        assert_eq!(c.read(0x1234), (0, MEM));
        assert_eq!(c.read(0x1234), (0, HIT_LATENCY));
        assert_eq!(c.memory.reads, 1);
    }

    #[test]
    fn write_is_cached_not_written_through() {
        let mut c = small();
        c.write(5, 42);
        assert_eq!(c.read(5), (42, HIT_LATENCY));
        assert_eq!(c.memory.peek(5), 0, "write-back: memory not updated yet");
        assert_eq!(c.peek(5), 42, "program-visible value comes from cache");
        assert_eq!(c.memory.writes, 0);
    }

    #[test]
    fn dirty_eviction_writes_back_and_value_survives() {
        let mut c = small();
        c.write(0, 42);
        c.access(SET_STRIDE);          // fills way 2 of set 0
        let (hit, cycles) = c.access(2 * SET_STRIDE); // evicts LRU = dirty line 0
        assert!(!hit);
        assert_eq!(cycles, 2 * MEM, "miss + write-back");
        assert_eq!(c.writebacks, 1);
        assert_eq!(c.memory.writes, 1);
        assert_eq!(c.memory.peek(0), 42);

        // Refetch evicts line 64, which is clean, so no second write-back.
        assert_eq!(c.read(0), (42, MEM));
        assert_eq!(c.writebacks, 1);
    }

    #[test]
    fn clean_eviction_costs_no_write_back() {
        let mut c = small();
        c.access(0);
        c.access(SET_STRIDE);
        assert_eq!(c.access(2 * SET_STRIDE), (false, MEM));
        assert_eq!(c.writebacks, 0);
    }

    #[test]
    fn write_allocate_preserves_rest_of_line() {
        let mut c = small();
        c.preload(0, &[1, 2, 3, 4]);
        assert_eq!(c.write(1, 99), MEM, "write miss fetches the line");
        assert_eq!(c.memory.reads, 1);
        c.flush(0);
        assert_eq!(
            [c.memory.peek(0), c.memory.peek(1), c.memory.peek(2), c.memory.peek(3)],
            [1, 99, 3, 4]
        );
    }

    #[test]
    fn flush_writes_back_dirty_line() {
        let mut c = small();
        c.write(7, 9);
        assert!(c.flush(7));
        assert_eq!(c.memory.peek(7), 9);
        assert_eq!(c.writebacks, 1);
        assert_eq!(c.read(7), (9, MEM), "flushed line misses but keeps its value");
    }

    #[test]
    fn flush_clean_or_absent_line() {
        let mut c = small();
        assert!(!c.flush(0), "not cached");
        c.access(0);
        assert!(c.flush(0));
        assert_eq!(c.writebacks, 0, "clean line needs no write-back");
        assert_eq!(c.access(0), (false, MEM));
    }

    #[test]
    fn preload_updates_cached_copy() {
        let mut c = small();
        c.read(0x20);
        c.preload(0x20, b"hi");
        assert_eq!(c.read(0x20), (b'h', HIT_LATENCY));
        assert_eq!(c.read(0x21), (b'i', HIT_LATENCY));
    }

    #[test]
    fn legacy_access_hit_miss_pattern_unchanged() {
        // 2-way LRU, all in set 0: 0 M, 64 M, 0 H, 128 M (evicts 64), 64 M (evicts 0)
        let mut c = small();
        let got: Vec<_> = [0, 64, 0, 128, 64].iter().map(|&a| c.access(a)).collect();
        assert_eq!(
            got,
            vec![(false, MEM), (false, MEM), (true, HIT_LATENCY), (false, MEM), (false, MEM)]
        );
        let s = c.stats();
        assert_eq!((s.total_hits, s.total_misses), (1, 4));
        assert_eq!(c.memory.writes, 0, "reads never cause write-backs");
    }

    #[test]
    fn line_address_round_trips() {
        let c = small();
        for addr in [0u64, 15, 16, 63, 64, 0x1234, 0xdead_beef] {
            let (tag, index, _) = c.decompose_address(addr);
            assert_eq!(c.line_address(tag, index), addr & !15);
        }
    }

    #[test]
    fn values_survive_eviction_in_every_cache_type() {
        let configs = [
            CacheConfig::direct_mapped(256, 16),
            CacheConfig::set_associative(256, 16, 4, ReplacementPolicy::FIFO),
            CacheConfig::fully_associative(256, 16, ReplacementPolicy::Random),
            CacheConfig::set_associative(256, 16, 4, ReplacementPolicy::MRU),
        ];
        for config in configs {
            let name = config.name.clone();
            let mut c = Cache::from_config(config);
            // Write far more lines than the cache holds, forcing evictions.
            for i in 0..64u64 {
                c.write(i * 16 + 3, i as u8);
            }
            assert!(c.writebacks > 0, "{name}: expected evictions");
            for i in 0..64u64 {
                assert_eq!(c.read(i * 16 + 3).0, i as u8, "{name}: line {i}");
            }
        }
    }

    // ---- MRU ------------------------------------------------------------------------
    // Fully associative, 4 ways, 16-byte lines: line n lives at address n * 16.
    fn mru4() -> Cache {
        Cache::from_config(CacheConfig::fully_associative(4 * 16, 16, ReplacementPolicy::MRU))
    }
    fn resident(c: &Cache) -> Vec<u64> {
        let mut tags: Vec<u64> = c.sets[0].lines.iter().filter(|l| l.valid).map(|l| l.tag).collect();
        tags.sort_unstable();
        tags
    }

    #[test]
    fn mru_fills_empty_lines_before_evicting() {
        let mut c = mru4();
        for n in 0..4u64 {
            assert!(!c.access(n * 16).0, "line {n} should miss");
        }
        assert_eq!(resident(&c), vec![0, 1, 2, 3], "no eviction while lines are empty");
    }

    #[test]
    fn mru_evicts_most_recently_used_line() {
        let mut c = mru4();
        for n in 0..4u64 {
            c.access(n * 16);
        }
        // Line 3 was used last; line 4 must replace it.
        c.access(4 * 16);
        assert_eq!(resident(&c), vec![0, 1, 2, 4]);
        // A hit makes line 1 the most recent, so line 5 replaces line 1.
        assert!(c.access(16).0);
        c.access(5 * 16);
        assert_eq!(resident(&c), vec![0, 2, 4, 5]);
    }

    #[test]
    fn mru_beats_lru_on_looping_scan() {
        // Loop over 5 lines on a 4-way cache, 10 times. LRU always evicts the
        // line needed next, so it misses on every access. MRU misses 16 times, which
        // equals OPT (Belady) on this sequence: MRU is optimal on looping scans.
        let scan = |policy| {
            let mut c = Cache::from_config(CacheConfig::fully_associative(4 * 16, 16, policy));
            let mut misses = 0;
            for _ in 0..10 {
                for n in 0..5u64 {
                    if !c.access(n * 16).0 {
                        misses += 1;
                    }
                }
            }
            misses
        };
        assert_eq!(scan(ReplacementPolicy::LRU), 50);
        assert_eq!(scan(ReplacementPolicy::MRU), 16);
    }
}

/// Bounded model checking of transparency: for any short sequence of operations on a
/// small cache, every read returns what a flat memory would. Run with `cargo kani`.
#[cfg(kani)]
mod kani_checks {
    use super::*;
    use crate::cache_config::ReplacementPolicy;

    /// Addresses 0..N: 8 two-byte lines, twice what each cache below holds, so lines get evicted.
    /// Operations per trace. 4 is enough to fill a set, evict a dirty line and read it back in
    /// the direct-mapped and 2-way caches; the 4-way fully associative cache would need 6, which
    /// is out of reach (see kani/README.md for run times).
    const N: u64 = 16;
    const OPS: usize = 4;
    /// Reads, writes and flushes before the preload in `check_preload`: enough to leave lines
    /// cached, clean or dirty, for the preload to patch.
    const PRELOAD_SETUP: usize = 3;
    /// Longest preload: with 2-byte lines, 4 bytes can cover 3 lines (e.g. bytes 1..=4).
    const MAX_PRELOAD: usize = 4;
    // Memory's stand-in map under Kani has one slot per address below its CAPACITY.
    const _: () = { assert!(N as usize <= crate::memory::flat_map::CAPACITY); };

    type Ideal = [u8; N as usize];

    fn any_address() -> u64 {
        let a: u64 = kani::any();
        kani::assume(a < N);
        a
    }

    /// A preload of an arbitrary block of 0 to MAX_PRELOAD bytes, possibly spanning several lines.
    fn preload(cache: &mut Cache, ideal: &mut Ideal) {
        let a = any_address();
        let len: usize = kani::any();
        kani::assume(len <= MAX_PRELOAD && a + len as u64 <= N);
        let bytes: [u8; MAX_PRELOAD] = kani::any();
        cache.preload(a, &bytes[..len]);
        for i in 0..len {
            ideal[a as usize + i] = bytes[i];
        }
    }

    /// Any `ops` reads, writes and flushes, in any order, each at an arbitrary address, on a fresh
    /// cache. Every read must return what the flat reference memory holds. Returns the cache and
    /// the reference memory, so `check_preload` can continue from them.
    fn check_transparency(config: CacheConfig, ops: usize) -> (Cache, Ideal) {
        let mut cache = Cache::from_config(config);
        let mut ideal = [0u8; N as usize];
        for _ in 0..ops {
            let a = any_address();
            match kani::any::<u8>() % 3 {
                0 => {
                    assert_eq!(cache.read(a).0, ideal[a as usize]);
                    // Guards against a vacuous pass: if no execution gets here, Kani reports this
                    // cover UNSATISFIABLE instead of the assertion silently "holding" on zero paths.
                    kani::cover!(true, "transparency: a read was checked");
                }
                1 => {
                    let v: u8 = kani::any();
                    cache.write(a, v);
                    ideal[a as usize] = v;
                }
                _ => {
                    cache.flush(a);
                }
            }
        }
        (cache, ideal)
    }

    /// Preload, checked on its own so neither formula has to hold every interleaving: any
    /// PRELOAD_SETUP reads, writes and flushes, then a preload, then a read of any address.
    fn check_preload(config: CacheConfig) {
        let (mut cache, mut ideal) = check_transparency(config, PRELOAD_SETUP);
        preload(&mut cache, &mut ideal);
        let a = any_address();
        assert_eq!(cache.read(a).0, ideal[a as usize]);
        kani::cover!(true, "preload: the read after it was checked");
    }

    /// An 8-byte cache of 2-byte lines. Built directly rather than with `CacheConfig::direct_mapped`
    /// etc.: their `format!` call for the name sends Kani through every `Debug`/`Display` impl in
    /// the program (formatting calls through function pointers), which it cannot get past.
    fn config(cache_type: CacheType, replacement_policy: ReplacementPolicy) -> CacheConfig {
        CacheConfig { cache_type, total_size: 8, line_size: 2, replacement_policy, name: String::new() }
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn transparency_direct_mapped() {
        // 4 sets x 1 way
        check_transparency(config(CacheType::DirectMapped, ReplacementPolicy::LRU), OPS);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn transparency_2way_lru() {
        // 2 sets x 2 ways
        check_transparency(config(CacheType::SetAssociative(2), ReplacementPolicy::LRU), OPS);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn transparency_2way_fifo() {
        check_transparency(config(CacheType::SetAssociative(2), ReplacementPolicy::FIFO), OPS);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn transparency_2way_random() {
        check_transparency(config(CacheType::SetAssociative(2), ReplacementPolicy::Random), OPS);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn transparency_fully_associative() {
        // 1 set x 4 ways
        check_transparency(config(CacheType::FullyAssociative, ReplacementPolicy::LRU), OPS);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn preload_direct_mapped() {
        check_preload(config(CacheType::DirectMapped, ReplacementPolicy::LRU));
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn preload_2way_lru() {
        check_preload(config(CacheType::SetAssociative(2), ReplacementPolicy::LRU));
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn preload_2way_fifo() {
        check_preload(config(CacheType::SetAssociative(2), ReplacementPolicy::FIFO));
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn preload_2way_random() {
        check_preload(config(CacheType::SetAssociative(2), ReplacementPolicy::Random));
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn preload_fully_associative() {
        check_preload(config(CacheType::FullyAssociative, ReplacementPolicy::LRU));
    }

    // ---- LRU's competitive ratio (Sleator & Tarjan) ----
    //
    // Claim: LRU with 2h lines misses at most twice as often as the optimal offline policy with
    // h lines. The offline side is not Belady's algorithm but an h-line cache whose victim on each
    // miss is chosen freely by Kani, so the check covers every demand-paging policy, OPT included
    // (and demand paging loses nothing: any policy can be made one without extra misses).

    /// Requests in a paging trace.
    const REQUESTS: usize = 8;
    const LINE: u64 = 2;

    /// Checks LRU with 2H lines (your `Cache`, fully associative) against any H-line policy.
    fn check_lru_competitive<const H: usize>() {
        let k = 2 * H;
        let mut lru = Cache::from_config(CacheConfig {
            cache_type: CacheType::FullyAssociative,
            total_size: k * LINE as usize,
            line_size: LINE as usize,
            replacement_policy: ReplacementPolicy::LRU,
            name: String::new(),
        });
        let mut alg: [Option<u64>; H] = [None; H];
        let (mut lru_misses, mut alg_misses) = (0u32, 0u32);
        for _ in 0..REQUESTS {
            let page = any_address() / LINE;
            if !lru.access(page * LINE).0 {
                lru_misses += 1;
            }
            let mut cached = false;
            let mut free = None;
            for i in 0..H {
                match alg[i] {
                    Some(p) if p == page => cached = true,
                    None if free.is_none() => free = Some(i),
                    _ => {}
                }
            }
            if !cached {
                alg_misses += 1;
                // Fill an empty line if there is one, else evict whichever line Kani picks.
                let slot = free.unwrap_or_else(|| {
                    let v: usize = kani::any();
                    kani::assume(v < H);
                    v
                });
                alg[slot] = Some(page);
            }
        }
        // Nothing is flushed, so each cache evicts on every miss after its first `size` fills.
        let lru_evictions = lru_misses.saturating_sub(k as u32);
        let alg_evictions = alg_misses.saturating_sub(H as u32);
        assert!(lru_misses <= 2 * alg_misses, "LRU misses at most twice the offline policy's");
        assert!(lru_evictions <= 2 * alg_evictions, "LRU evicts at most twice as often as the offline policy");
        // Non-vacuity: LRU really can lose to an offline cache half its size.
        kani::cover!(lru_misses > alg_misses, "LRU misses more than the offline policy");
        // The tight ratio is k/(k-h+1) plus an additive term; can the ratio alone be exceeded?
        kani::cover!(
            (k - H + 1) as u32 * lru_misses > k as u32 * alg_misses,
            "LRU exceeds the k/(k-h+1) ratio without an additive term"
        );
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn lru_competitive_h1() {
        // LRU with 2 lines vs any policy with 1
        check_lru_competitive::<1>();
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn lru_competitive_h2() {
        // LRU with 4 lines vs any policy with 2
        check_lru_competitive::<2>();
    }
}

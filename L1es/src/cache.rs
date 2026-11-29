// src/cache.rs

use vstd::prelude::*;
use crate::set::CacheSet;
use crate::line::CacheLine;
use crate::cache_config::{CacheConfig, CacheType};
use crate::memory::Memory;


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
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma_pow2_adds, lemma2_to64};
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

impl Cache {

    /// `tag` fits in the tag field: shifting it into place loses no bits.
    pub open spec fn tag_fits(&self, tag: u64) -> bool {
        let s = (self.offset_bits + self.index_bits) as u64;
        (tag << s) >> s == tag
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

    pub open spec fn transparency_invariant(&self) -> bool {
        forall |index: usize, tag: u64, way: int| 
            0 <= index < self.sets.len() 
            ==> 0 <= way < self.sets[index as int].lines.len() 
            ==> self.sets[index as int].lines[way].is_hit(tag)
            ==> !self.sets[index as int].lines[way].dirty
            ==> self.memory@[self.line_address(tag, index)] == self.sets[index as int].lines[way].data@
    }

    /// The line at (`index`, `way`).
    pub open spec fn line(&self, index: usize, way: usize) -> CacheLine {
        self.sets[index as int].lines[way as int]
    }

    /// `self` is `old` with the line at (`index`, `way`) replaced by `l`;
    /// every other line, and every other field of every set, is unchanged.
    pub open spec fn line_updated(&self, old: &Cache, index: usize, way: usize, l: CacheLine) -> bool {
        &&& self.sets.len() == old.sets.len()
        &&& forall|j: int| 0 <= j < old.sets.len() && j != index ==> #[trigger] self.sets[j] == old.sets[j]
        &&& self.sets[index as int] == (CacheSet { lines: self.sets[index as int].lines, ..old.sets[index as int] })
        &&& self.sets[index as int].lines@ == old.sets[index as int].lines@.update(way as int, l)
    }

    /// Line (`i`, `w`) is a valid, dirty copy of the memory line at `base`:
    /// for that line, the cache (not memory) holds the current bytes.
    pub open spec fn holds_dirty(&self, i: int, w: int, base: u64) -> bool {
        &&& 0 <= i < self.sets.len()
        &&& 0 <= w < self.sets[i].lines.len()
        &&& self.sets[i].lines[w].valid
        &&& self.sets[i].lines[w].dirty
        &&& self.line_address(self.sets[i].lines[w].tag, i as usize) == base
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

    /// No two valid lines cache the same memory line.
    pub open spec fn unique_lines(&self) -> bool {
        forall|i1: int, w1: int, i2: int, w2: int|
            #![trigger self.sets[i1].lines[w1], self.sets[i2].lines[w2]]
            0 <= i1 < self.sets.len() && 0 <= w1 < self.sets[i1].lines.len()
            && 0 <= i2 < self.sets.len() && 0 <= w2 < self.sets[i2].lines.len()
            && self.sets[i1].lines[w1].valid && self.sets[i2].lines[w2].valid
            && (i1 != i2 || w1 != w2)
            ==> self.line_address(self.sets[i1].lines[w1].tag, i1 as usize)
                != self.line_address(self.sets[i2].lines[w2].tag, i2 as usize)
    }

    pub open spec fn valid(&self) -> bool {
        &&& self.offset_bits + self.index_bits < 64
        &&& self.memory.valid()
        &&& self.unique_lines()
        // every index that fits in index_bits names a set, and nothing more
        &&& self.sets.len() == pow2(self.index_bits as nat)
        // valid lines hold tags that came from an address
        &&& forall|i: int, w: int| 0 <= i < self.sets.len() && 0 <= w < self.sets[i].lines.len()
                && #[trigger] self.sets[i].lines[w].valid ==> self.tag_fits(self.sets[i].lines[w].tag)
        &&& forall |i: int| 
            0 <= i < self.sets.len()
            ==> #[trigger] self.sets[i].valid() && self.sets[i].line_size@ == self.line_size
        &&& self.memory.line_size == self.line_size 
        &&& self.transparency_invariant() 
        &&& pow2(self.offset_bits as nat) == self.line_size
        &&& self.offset_bits + self.index_bits < 64
    }

    /// Decompose address into (tag, index, offset)
    fn decompose_address(&self, address: u64) -> (res: (u64, usize, usize)) 
        requires self.valid()
        ensures {
            &&& address == self.line_address(res.0, res.1) | (res.2 as u64)
            &&& res.1 < self.sets.len()
            &&& self.tag_fits(res.0)
            // (tag, index) names the line containing `address`
            &&& self.line_address(res.0, res.1) == address - address % (self.line_size as u64)
            &&& res.2 == address % (self.line_size as u64)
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
        // address == (tag << (self.offset_bits + self.index_bits)) | ((index as u64) << self.offset_bits) | offset 
        // address == ((address >> (o + i)) << (o + i)) | ((address >> o) & (1 << i) - 1)) << o | address & ((1 << o) - 1)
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
            assert(la == address - off);
            assert(la == self.line_address(tag, index));
        }
  
        (tag, index, offset)
    }

    /// Write a line back to memory if it is valid and dirty. Returns true if it did.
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
            assert(self.sets[index as int].valid() && self.sets[index as int].line_size@ == self.line_size);
            assert(line.data.len() == self.line_size);
        }
        self.memory.write_line(base, &line.data);
        self.sets[index].lines[way].dirty = false;
        self.writebacks += 1;
        proof {
            let a = base;
            let new_line = self.sets[index as int].lines[way as int];
            // the touched set is still valid: only a dirty bit changed
            assert(self.sets[index as int].lines@ =~= old_c.sets[index as int].lines@.update(way as int, new_line));
            assert forall|i: int| 0 <= i < self.sets.len() implies
                #[trigger] self.sets[i].valid() && self.sets[i].line_size@ == self.line_size
            by {
                // restating valid()'s per-set quantifier for old_c lets it fire at i
                assert(forall |k: int| 0 <= k < old_c.sets.len() ==> #[trigger] old_c.sets[k].valid() && old_c.sets[k].line_size@ == old_c.line_size);
                assert(self.sets.len() == old_c.sets.len());
                assert(old_c.valid());
                assert(0 <= i < old_c.sets.len());
                assert(old_c.sets[i].valid());
                assert(old_c.sets[i].line_size@ == old_c.line_size);
                if i == index as int {
                    assert forall|w: int| 0 <= w < self.sets[i].lines.len() implies
                        #[trigger] self.sets[i].lines[w].data.len() == self.sets[i].line_size@
                    by {
                        assert(old_c.sets[i].lines[w].data.len() == old_c.sets[i].line_size@);
                    }
                }
            }
            // lines are unchanged except for one dirty bit, so uniqueness carries over
            assert forall|i1: int, w1: int, i2: int, w2: int|
                0 <= i1 < self.sets.len() && 0 <= w1 < self.sets[i1].lines.len()
                && 0 <= i2 < self.sets.len() && 0 <= w2 < self.sets[i2].lines.len()
                && self.sets[i1].lines[w1].valid && self.sets[i2].lines[w2].valid
                && (i1 != i2 || w1 != w2)
                implies #[trigger] self.line_address(self.sets[i1].lines[w1].tag, i1 as usize)
                    != #[trigger] self.line_address(self.sets[i2].lines[w2].tag, i2 as usize)
            by {
                assert(old_c.sets[i1].lines[w1].tag == self.sets[i1].lines[w1].tag);
                assert(old_c.sets[i2].lines[w2].tag == self.sets[i2].lines[w2].tag);
                assert(old_c.sets[i1].lines[w1].valid && old_c.sets[i2].lines[w2].valid);
                assert(old_c.line_address(old_c.sets[i1].lines[w1].tag, i1 as usize)
                    != old_c.line_address(old_c.sets[i2].lines[w2].tag, i2 as usize));
            }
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
                    let l = old_c.sets[i as int].lines[w];
                    assert(l == self.sets[i as int].lines[w]);
                    // fire unique_lines on (i, w) vs the written line
                    assert(old_c.sets[i as int].lines[w] != old_c.sets[index as int].lines[way as int]
                        || old_c.line_address(l.tag, i) != a);
                    assert(old_c.line_address(l.tag, i) != a);
                }
            }
        }
        true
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

    /// Validity depends only on geometry, memory contents, and each line's
    /// valid/dirty/tag/data bits; changing anything else (counters, LRU state,
    /// FIFO pointers) keeps a valid cache valid.
    proof fn lemma_valid_same_lines(old: &Cache, new: &Cache)
        requires
            old.valid(),
            new.offset_bits == old.offset_bits,
            new.index_bits == old.index_bits,
            new.line_size == old.line_size,
            new.memory.valid(),
            new.memory@ == old.memory@,
            new.memory.line_size == old.memory.line_size,
            new.sets.len() == old.sets.len(),
            forall|i: int| #![trigger new.sets[i]] 0 <= i < old.sets.len() ==> {
                &&& new.sets[i].valid()
                &&& new.sets[i].line_size == old.sets[i].line_size
                &&& new.sets[i].lines.len() == old.sets[i].lines.len()
            },
            forall|i: int, w: int| #![trigger new.sets[i].lines[w]]
                0 <= i < old.sets.len() && 0 <= w < old.sets[i].lines.len() ==> {
                &&& new.sets[i].lines[w].valid == old.sets[i].lines[w].valid
                &&& new.sets[i].lines[w].dirty == old.sets[i].lines[w].dirty
                &&& new.sets[i].lines[w].tag == old.sets[i].lines[w].tag
                &&& new.sets[i].lines[w].data == old.sets[i].lines[w].data
            },
        ensures new.valid(),
    {
        assert forall|i: int| 0 <= i < new.sets.len() implies
            #[trigger] new.sets[i].valid() && new.sets[i].line_size@ == new.line_size
        by {
            assert(forall |k: int| 0 <= k < old.sets.len() ==> #[trigger] old.sets[k].valid() && old.sets[k].line_size@ == old.line_size);
            assert(old.sets[i].valid());
            assert(new.sets[i].line_size == old.sets[i].line_size);
        }
        assert forall|i: int, w: int| 0 <= i < new.sets.len() && 0 <= w < new.sets[i].lines.len()
            && #[trigger] new.sets[i].lines[w].valid implies new.tag_fits(new.sets[i].lines[w].tag)
        by {
            assert(old.sets[i].lines[w].valid);
        }
        assert forall|i1: int, w1: int, i2: int, w2: int|
            0 <= i1 < new.sets.len() && 0 <= w1 < new.sets[i1].lines.len()
            && 0 <= i2 < new.sets.len() && 0 <= w2 < new.sets[i2].lines.len()
            && new.sets[i1].lines[w1].valid && new.sets[i2].lines[w2].valid
            && (i1 != i2 || w1 != w2)
            implies #[trigger] new.line_address(new.sets[i1].lines[w1].tag, i1 as usize)
                != #[trigger] new.line_address(new.sets[i2].lines[w2].tag, i2 as usize)
        by {
            assert(old.sets[i1].lines[w1].valid && old.sets[i2].lines[w2].valid);
            assert(old.sets[i1].lines[w1].tag == new.sets[i1].lines[w1].tag);
            assert(old.sets[i2].lines[w2].tag == new.sets[i2].lines[w2].tag);
        }
        assert forall|i: usize, t: u64, w: int|
            0 <= i < new.sets.len()
            && 0 <= w < new.sets[i as int].lines.len()
            && new.sets[i as int].lines[w].is_hit(t)
            && !new.sets[i as int].lines[w].dirty
            implies new.memory@[new.line_address(t, i)] == new.sets[i as int].lines[w].data@
        by {
            let l = new.sets[i as int].lines[w];
            assert(old.sets[i as int].lines[w].is_hit(t) && !old.sets[i as int].lines[w].dirty);
            // instance of old's transparency_invariant
            assert(old.memory@[old.line_address(t, i)] == old.sets[i as int].lines[w].data@);
        }
    }

    /// Filling one line with a clean copy of memory keeps the cache valid, provided the
    /// line's tag fits and no other way of that set already holds the same tag.
    proof fn lemma_valid_after_fill(old: &Cache, new: &Cache, index: usize, way: usize)
        requires
            old.valid(),
            new.offset_bits == old.offset_bits,
            new.index_bits == old.index_bits,
            new.line_size == old.line_size,
            new.memory.valid(),
            new.memory@ == old.memory@,
            new.memory.line_size == old.memory.line_size,
            new.sets.len() == old.sets.len(),
            index < old.sets.len(),
            way < old.sets[index as int].lines.len(),
            forall|i: int| #![trigger new.sets[i]] 0 <= i < old.sets.len() ==> {
                &&& new.sets[i].valid()
                &&& new.sets[i].line_size == old.sets[i].line_size
                &&& new.sets[i].lines.len() == old.sets[i].lines.len()
            },
            // every other line is unchanged in the bits validity depends on
            forall|i: int, w: int| #![trigger new.sets[i].lines[w]]
                0 <= i < old.sets.len() && 0 <= w < old.sets[i].lines.len() && (i != index || w != way) ==> {
                &&& new.sets[i].lines[w].valid == old.sets[i].lines[w].valid
                &&& new.sets[i].lines[w].dirty == old.sets[i].lines[w].dirty
                &&& new.sets[i].lines[w].tag == old.sets[i].lines[w].tag
                &&& new.sets[i].lines[w].data == old.sets[i].lines[w].data
            },
            // the filled line: valid, clean, a real tag, and matching memory
            new.line(index, way).valid,
            !new.line(index, way).dirty,
            old.tag_fits(new.line(index, way).tag),
            new.memory@[new.line_address(new.line(index, way).tag, index)] == new.line(index, way).data@,
            // no other way of the set already caches that tag
            forall|w: int| #![trigger old.sets[index as int].lines[w]]
                0 <= w < old.sets[index as int].lines.len() && w != way
                ==> !old.sets[index as int].lines[w].is_hit(new.line(index, way).tag),
        ensures new.valid(),
    {
        let t = new.line(index, way).tag;
        let o = old.offset_bits as u64;
        let ib = old.index_bits as u64;
        // 1 << index_bits == pow2(index_bits) == sets.len(), for the injectivity lemma
        lemma2_to64();
        lemma_pow2_strictly_increases(ib as nat, 64);
        lemma_u64_shl_is_mul(1, ib);

        assert forall|i: int| 0 <= i < new.sets.len() implies
            #[trigger] new.sets[i].valid() && new.sets[i].line_size@ == new.line_size
        by {
            // kept inside this `by` block: a top-level `assert(forall ...)` statement
            // crashes verus-analyzer 0.3.264 (hir_ty closure walk, "unreachable code")
            assert(forall |k: int| 0 <= k < old.sets.len() ==> #[trigger] old.sets[k].valid() && old.sets[k].line_size@ == old.line_size);
            assert(old.sets[i].valid());
            assert(new.sets[i].line_size == old.sets[i].line_size);
        }
        assert forall|i: int, w: int| 0 <= i < new.sets.len() && 0 <= w < new.sets[i].lines.len()
            && #[trigger] new.sets[i].lines[w].valid implies new.tag_fits(new.sets[i].lines[w].tag)
        by {
            if i != index || w != way {
                assert(old.sets[i].lines[w].valid);
            }
        }
        assert forall|i1: int, w1: int, i2: int, w2: int|
            0 <= i1 < new.sets.len() && 0 <= w1 < new.sets[i1].lines.len()
            && 0 <= i2 < new.sets.len() && 0 <= w2 < new.sets[i2].lines.len()
            && new.sets[i1].lines[w1].valid && new.sets[i2].lines[w2].valid
            && (i1 != i2 || w1 != w2)
            implies #[trigger] new.line_address(new.sets[i1].lines[w1].tag, i1 as usize)
                != #[trigger] new.line_address(new.sets[i2].lines[w2].tag, i2 as usize)
        by {
            let filled1 = i1 == index && w1 == way;
            let filled2 = i2 == index && w2 == way;
            if !filled1 && !filled2 {
                assert(old.sets[i1].lines[w1].valid && old.sets[i2].lines[w2].valid);
                assert(old.sets[i1].lines[w1].tag == new.sets[i1].lines[w1].tag);
                assert(old.sets[i2].lines[w2].tag == new.sets[i2].lines[w2].tag);
            } else {
                // one side is the filled line; name the other (i', w')
                let (ip, wp) = if filled1 { (i2, w2) } else { (i1, w1) };
                let tp = new.sets[ip].lines[wp].tag;
                assert(old.sets[ip].lines[wp].valid && old.sets[ip].lines[wp].tag == tp);
                assert(old.tag_fits(tp));
                if new.line_address(t, index) == new.line_address(tp, ip as usize) {
                    lemma_line_address_injective(o, ib, t, index as u64, tp, ip as u64);
                    // same set and same tag: the lookup would have hit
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

    /// Ensure the line containing `address` is cached.
    /// Returns (set_index, way, hit, cycles).
    fn get_line(&mut self, address: u64) -> (res: (usize, usize, bool, u64))
        requires
            old(self).valid(),
            old(self).counters_ok(),
        ensures ({
            let (set, way, hit, cycles) = res;
            let line = final(self).line(set, way);
            let base = (address - address % (old(self).line_size as u64)) as u64;
            &&& final(self).valid()
            &&& final(self).offset_bits == old(self).offset_bits
            &&& final(self).index_bits == old(self).index_bits
            &&& final(self).line_size == old(self).line_size
            // (set, way) is in the cache and now holds the line containing `address`
            &&& set < final(self).sets.len()
            &&& way < final(self).sets[set as int].lines.len()
            &&& line.valid
            &&& final(self).line_address(line.tag, set) == address - address % (old(self).line_size as u64)
            // a hit means the line was already cached in that set
            &&& hit == exists|w: int| 0 <= w < old(self).sets[set as int].lines.len()
                    && #[trigger] old(self).sets[set as int].lines[w].is_hit(line.tag)
            // hits cost HIT_LATENCY; misses cost one memory access, two if a dirty victim was written back
            &&& hit ==> cycles == HIT_LATENCY
            &&& !hit ==> (cycles == old(self).memory.latency || cycles == 2 * old(self).memory.latency)
            // the line holds the current contents of `base`: the dirty cached copy if there is one,
            // otherwise what memory holds
            &&& forall|i: int, w: int| #[trigger] old(self).holds_dirty(i, w, base)
                    ==> line.data@ == old(self).sets[i].lines[w].data@
            &&& (forall|i: int, w: int| !#[trigger] old(self).holds_dirty(i, w, base))
                    ==> line.data@ == old(self).memory@[base]
        }),
    {
        let ghost c0 = *self;
        self.timestamp += 1;
        let (tag, index, _offset) = self.decompose_address(address);
        let ghost c1 = *self;
        proof {
            // lookup's preconditions: the set is valid and its counters have room
            // (`assert forall ... by`, not `assert(forall ...)`: the latter crashes verus-analyzer)
            assert forall |k: int| 0 <= k < c1.sets.len() implies #[trigger] c1.sets[k].valid() by {}
            assert(c1.sets[index as int].valid());
        }

        if let Some(way) = self.sets[index].lookup(tag, self.timestamp) {
            proof {
                Cache::lemma_valid_same_lines(&c1, self);
                assert(c0.sets[index as int].lines[way as int].is_hit(tag));
                assert(self.valid());
                assert(index < self.sets.len());
                assert(way < self.sets[index as int].lines.len());
                assert(self.line(index, way).valid);
                assert(self.line(index, way).tag == tag);
                assert(self.line_address(tag, index) == address - address % (c0.line_size as u64));
                let base = (address - address % (c0.line_size as u64)) as u64;
                let hl = c0.sets[index as int].lines[way as int];
                assert(self.line(index, way).data == hl.data);
                // any dirty copy of `base` is this very line (unique_lines)
                assert forall|i: int, w: int| #[trigger] c0.holds_dirty(i, w, base)
                    implies self.line(index, way).data@ == c0.sets[i].lines[w].data@
                by {
                    if i != index as int || w != way as int {
                        assert(c0.line_address(c0.sets[i].lines[w].tag, i as usize)
                            != c0.line_address(c0.sets[index as int].lines[way as int].tag, index));
                    }
                }
                // no dirty copy: the hit line is clean, so it matches memory (transparency)
                if forall|i: int, w: int| !#[trigger] c0.holds_dirty(i, w, base) {
                    assert(!c0.holds_dirty(index as int, way as int, base));
                    assert(!hl.dirty);
                    assert(c0.memory@[c0.line_address(tag, index)] == hl.data@);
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
        }

        proof {
            // fill's preconditions: a full line of data, and room in the line's counter
            assert(c5.sets[index as int].valid() && c5.sets[index as int].line_size@ == c5.line_size);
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

            // nothing caches `base`: a copy would be in set `index` with tag `tag`, and the lookup missed
            assert forall|i: int, w: int| #[trigger] c0.holds_dirty(i, w, base)
                implies self.line(index, way).data@ == c0.sets[i].lines[w].data@
            by {
                let tp = c0.sets[i].lines[w].tag;
                assert(c0.sets[i].lines[w].valid);
                c0.lemma_line_address_injective_cache(tp, i as usize, tag, index);
                assert(c1.sets[index as int].lines[w].is_hit(tag));
            }
            // the victim's write-back (if any) went to a different address, so memory at `base`
            // is unchanged and the filled data is what memory held
            if wrote {
                let vt = c3.sets[index as int].lines[way as int].tag;
                assert(c3.sets[index as int].lines[way as int] == c1.sets[index as int].lines[way as int]);
                assert(c0.sets[index as int].lines[way as int].valid);
                if c3.line_address(vt, index) == base {
                    c0.lemma_line_address_injective_cache(vt, index, tag, index);
                    assert(c1.sets[index as int].lines[way as int].is_hit(tag));
                }
                assert(c4.memory@[base] == c3.memory@[base]);
            }
            assert(c3.memory@ == c0.memory@);
            assert(self.line(index, way).data@ == c0.memory@[base]);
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
        ensures ({
            let base = (address - address % (old(self).line_size as u64)) as u64;
            let off = (address % (old(self).line_size as u64)) as int;
            &&& final(self).valid()
            &&& forall|i: int, w: int| #[trigger] old(self).holds_dirty(i, w, base)
                    ==> res.0 == old(self).sets[i].lines[w].data@[off]
            // no dirty copy: the byte comes from memory
            &&& (forall|i: int, w: int| !#[trigger] old(self).holds_dirty(i, w, base))
                    ==> res.0 == old(self).memory@[base][off]
        }),
    {
        let (set, way, _hit, cycles) = self.get_line(address);
        let (_, _, offset) = self.decompose_address(address);
        proof {
            // offset is in bounds: offset == address % line_size < line_size == data.len()
            lemma_pow2_pos(self.offset_bits as nat);
            assert(self.sets[set as int].valid() && self.sets[set as int].line_size@ == self.line_size);
            assert(self.line(set, way).data.len() == self.line_size);
        }
        (self.sets[set].lines[way].data[offset], cycles)
    }

}

}

impl Cache {
    /// Create a new cache from configuration
    pub fn from_config(config: CacheConfig) -> Self {
        let num_sets = config.num_sets();
        let associativity = config.associativity();
        let line_size = config.line_size;
        
        let mut sets = Vec::with_capacity(num_sets);
        for _ in 0..num_sets {
            sets.push(CacheSet::new(associativity, line_size, config.replacement_policy));
        }
        
        let index_bits = if num_sets > 1 { (num_sets as f64).log2() as usize } else { 0 };
        let offset_bits = (line_size as f64).log2() as usize;
        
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
    pub fn detailed_stats(&self) -> Vec<SetStats> {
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
}

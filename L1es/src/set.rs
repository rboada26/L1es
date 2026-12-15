// src/set.rs

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::relations::associative;
use crate::line::CacheLine;
use crate::cache_config::ReplacementPolicy;
use crate::paging::Policy;
#[cfg(verus_keep_ghost)]
use crate::paging::{state, faults};

// Under Kani, a set's ways live in a fixed-size array instead of on the heap; see fixed_vec.rs.
#[cfg(kani)]
type Vec<T> = crate::fixed_vec::FixedVec<T, { crate::fixed_vec::MAX_WAYS }>;

verus! {

pub struct CacheSet {
    pub lines: Vec<CacheLine>,
    pub associativity: usize,        // Number of lines in this set (e.g., 8-way)
    pub access_count: u64,           // Total accesses to this set
    pub hit_count: u64,              // Cache hits in this set
    pub miss_count: u64,             // Cache misses in this set
    pub replacement_policy: ReplacementPolicy, // How to choose victim for replacement
    pub fifo_index: usize,           // For FIFO replacement
    pub line_size: Ghost<usize>,     // spec-only: every line's data has this length
    pub history: Ghost<Seq<u64>>,    // spec-only: tags looked up in this set, oldest first
}

impl CacheSet {

    pub open spec fn valid(&self) -> bool {
        &&& self.lines.len() == self.associativity 
        &&& self.fifo_index < self.associativity   // also implies associativity > 0
        &&& forall |i: int|  
            0 <= i < self.lines.len()
            ==> #[trigger] self.lines[i].data.len() == self.line_size@
    }

    /// Create a new cache set with given associativity and line size
    pub fn new(associativity: usize, line_size: usize, policy: ReplacementPolicy) -> (res: Self) 
        requires associativity > 0,   // fifo_index starts at 0, and valid() needs 0 < associativity
        ensures {
            &&& res == CacheSet {
                associativity: associativity,
                access_count: 0,
                hit_count: 0,
                miss_count: 0,
                replacement_policy: policy,
                fifo_index: 0,
                lines: res.lines,
                line_size: Ghost(line_size),
                history: Ghost(Seq::empty()),
            }  
            &&& res.tracks_lru(0)
            &&& res.tracks_fifo()
            &&& res.tracks_mru(0)
            &&& forall|i: int| 0 <= i < res.lines.len() ==> #[trigger] res.lines@[i].new_cache_line(line_size)
            &&& res.lines.len() == associativity as int
            &&& res.valid()
        },    
    {
        let mut lines: Vec<CacheLine> = Vec::with_capacity(associativity);
        for k in 0..associativity
            invariant
                k <= associativity,
                lines.len() == k,  
                forall|i: int| 0 <= i < k ==> #[trigger] lines@[i].new_cache_line(line_size),
        {
            lines.push(CacheLine::new(line_size));
        }
        
        let res = CacheSet {
            lines,
            associativity,
            access_count: 0,
            hit_count: 0,
            miss_count: 0,
            replacement_policy: policy,
            fifo_index: 0,
            line_size: Ghost(line_size),
            history: Ghost(Seq::empty()),
        };
        proof {
            // no line is valid yet, and the abstract LRU list starts empty
            assert forall|w: int| 0 <= w < res.lines.len() implies !(#[trigger] res.lines@[w]).valid by {
                assert(res.lines@[w].new_cache_line(line_size));
            }
            lemma_count_valid_none(res.lines@, res.lines.len() as int);
            assert(res.lru_order() =~= Seq::<u64>::empty());
            assert(res.fifo_order() =~= Seq::<u64>::empty());
            assert(res.mru_order() =~= Seq::<u64>::empty());
            assert forall|i: int| 0 <= i < res.lines.len()
                implies #[trigger] res.lines[i].data.len() == res.line_size@
            by {
                // fire the loop invariant's quantifier at i: new lines have data.len() == line_size
                assert(res.lines@[i].new_cache_line(line_size));
            }
        }
        res
        
    }

    /// Find the way holding `tag` without affecting statistics or LRU state.
    pub fn find(&self, tag: u64) -> (res: Option<usize>)
        ensures {
            match res {
                Some(i) => i < self.lines.len() && self.lines@[i as int].is_hit(tag),
                None => forall |i: int| 0 <= i < self.lines.len() ==> ! #[trigger] self.lines@[i as int].is_hit(tag)
            }
        },
    {
        self.lines.iter().position(|line: &CacheLine| -> (b: bool)
            ensures b == line.is_hit(tag)   
        {
            line.is_hit(tag)
        })
    }

    /// Look up `tag` as a counted access. Returns Some(way) on a hit (and
    /// touches the line), or None on a miss. On a miss the caller must pick a
    /// victim with `choose_victim` and fill it.
    pub fn lookup(&mut self, tag: u64, timestamp: u64) -> (res: Option<usize>)
        requires {
            &&& old(self).valid()
            &&& old(self).access_count < u64::MAX
            &&& old(self).hit_count < u64::MAX
            &&& old(self).miss_count < u64::MAX
            // `touch` bumps the hit line's own counter
            &&& forall|i: int| 0 <= i < old(self).lines.len() ==>
                    #[trigger] old(self).lines@[i].access_count < u64::MAX
        },
        ensures {
            &&& final(self).valid()
            &&& match res {
                // hit: way `w` held the tag; only that line is touched, hit_count goes up
                Some(w) => {
                    &&& w < old(self).lines.len()
                    &&& old(self).lines@[w as int].is_hit(tag)
                    &&& final(self).lines@ == old(self).lines@.update(w as int, CacheLine {
                            last_access: timestamp,
                            access_count: (old(self).lines@[w as int].access_count + 1) as u64,
                            ..old(self).lines@[w as int]
                        })
                    &&& *final(self) == (CacheSet {
                            access_count: (old(self).access_count + 1) as u64,
                            hit_count: (old(self).hit_count + 1) as u64,
                            lines: final(self).lines,
                            history: Ghost(old(self).history@.push(tag)),
                            ..*old(self)
                        })
                },
                // miss: no line held the tag; lines untouched, miss_count goes up
                None => {
                    &&& forall|i: int| 0 <= i < old(self).lines.len() ==>
                            !#[trigger] old(self).lines@[i].is_hit(tag)
                    &&& *final(self) == (CacheSet {
                            access_count: (old(self).access_count + 1) as u64,
                            miss_count: (old(self).miss_count + 1) as u64,
                            history: Ghost(old(self).history@.push(tag)),
                            ..*old(self)
                        })
                },
            }
        },
    {
        self.access_count += 1;
        self.history = Ghost(self.history@.push(tag));

        if let Some(way) = self.find(tag) {
            self.lines[way].touch(timestamp);
            self.hit_count += 1;
            return Some(way);
        }

        self.miss_count += 1;
        None
    }


    /// Find LRU (Least Recently Used) victim
    fn find_lru_victim(&self) -> (res: usize)
        requires self.valid() && self.lines.len() > 0 
        ensures {
            &&& res < self.lines.len()
            &&& forall |i: int|
                0 <= i < self.lines.len()
                ==> self.lines[res as int].last_access <= #[trigger] self.lines[i].last_access
        },
    {
        let mut lru_idx = 0;
        let mut oldest_time = self.lines[0].last_access;
        
        for i in 0..self.lines.len()
            invariant 
                oldest_time == self.lines[lru_idx as int].last_access,
                i <= self.lines.len(),
                lru_idx < self.lines.len(),
                lru_idx <= i,
                forall |j: int| 0 <= j < i ==> oldest_time <= #[trigger] self.lines[j].last_access,
        {
            if self.lines[i].last_access < oldest_time {
                oldest_time = self.lines[i].last_access;
                lru_idx = i;
            }
        }
        
        lru_idx
    }

    /// Find MRU (Most Recently Used) victim: the line with the newest access time.
    /// Mirror image of `find_lru_victim`.
    fn find_mru_victim(&self) -> (res: usize)
        requires self.valid() && self.lines.len() > 0
        ensures {
            &&& res < self.lines.len()
            &&& forall |i: int|
                0 <= i < self.lines.len()
                ==> #[trigger] self.lines[i].last_access <= self.lines[res as int].last_access
        },
    {
        let mut mru_idx = 0;
        let mut newest_time = self.lines[0].last_access;

        for i in 0..self.lines.len()
            invariant
                newest_time == self.lines[mru_idx as int].last_access,
                i <= self.lines.len(),
                mru_idx < self.lines.len(),
                mru_idx <= i,
                forall |j: int| 0 <= j < i ==> #[trigger] self.lines[j].last_access <= newest_time,
        {
            if self.lines[i].last_access > newest_time {
                newest_time = self.lines[i].last_access;
                mru_idx = i;
            }
        }

        mru_idx
    }

    /// Find FIFO (First In, First Out) victim
    fn find_fifo_victim(&mut self) -> (res: usize)
        requires self.valid(),
        ensures {
            &&& res == old(self).fifo_index
            &&& final(self).valid()
            &&& *final(self) == (CacheSet {
                fifo_index: ((old(self).fifo_index + 1) % old(self).associativity as int) as usize,
                ..*old(self)
            })
        },
    {
        let victim = self.fifo_index;
        self.fifo_index = (self.fifo_index + 1) % self.associativity;
        victim
    }
    
    /// Find random victim
    fn find_random_victim(&self) -> (res: usize)
        requires self.associativity > 0 
        returns (self.access_count as usize) % self.associativity
    {
        // Simple pseudo-random based on access count
        (self.access_count as usize) % self.associativity
    }

    /// Choose the way to fill on a miss: an invalid line if there is one,
    /// otherwise a victim chosen by the replacement policy. Does not modify
    /// the victim; the caller writes it back (if dirty) and refills it.
    pub fn choose_victim(&mut self) -> (res: usize)
        requires old(self).valid(),
        ensures {
            &&& res < final(self).lines.len()
            &&& final(self).valid()
            // only the FIFO pointer can change; the victim itself is not modified
            &&& *final(self) == (CacheSet { fifo_index: final(self).fifo_index, ..*old(self) })
            &&& if exists|i: int| 0 <= i < old(self).lines.len() && !#[trigger] old(self).lines[i].valid {
                // an invalid line is free: use the first one, no policy state touched
                &&& !old(self).lines[res as int].valid
                &&& forall|i: int| 0 <= i < res ==> #[trigger] old(self).lines[i].valid
                &&& final(self).fifo_index == old(self).fifo_index
            } else {
                // set is full: the replacement policy picks
                match old(self).replacement_policy {
                    ReplacementPolicy::LRU => {
                        &&& forall|i: int| 0 <= i < old(self).lines.len() ==>
                                old(self).lines[res as int].last_access <= #[trigger] old(self).lines[i].last_access
                        &&& final(self).fifo_index == old(self).fifo_index
                    },
                    ReplacementPolicy::FIFO => {
                        &&& res == old(self).fifo_index
                        &&& final(self).fifo_index ==
                                ((old(self).fifo_index + 1) % old(self).associativity as int) as usize
                    },
                    ReplacementPolicy::Random => {
                        &&& res == (old(self).access_count as usize) % old(self).associativity
                        &&& final(self).fifo_index == old(self).fifo_index
                    },
                    ReplacementPolicy::MRU => {
                        &&& forall|i: int| 0 <= i < old(self).lines.len() ==>
                                #[trigger] old(self).lines[i].last_access <= old(self).lines[res as int].last_access
                        &&& final(self).fifo_index == old(self).fifo_index
                    },
                }
            }
        },
    {
        if let Some(way) = self.lines.iter().position(|line: &CacheLine| -> (b: bool)
            ensures b == !line.valid
        {
            !line.valid
        }) {
            return way;
        }

        match self.replacement_policy {
            ReplacementPolicy::LRU => self.find_lru_victim(),
            ReplacementPolicy::FIFO => self.find_fifo_victim(),
            ReplacementPolicy::Random => self.find_random_victim(),
            ReplacementPolicy::MRU => self.find_mru_victim(),
        }
    }


    // ---------------------------------------------------------------------------------
    // Refinement: with LRU, a set behaves like the abstract LRU list of `paging.rs`
    // ---------------------------------------------------------------------------------

    /// The abstract LRU list after this set's lookups so far.
    pub open spec fn lru_order(&self) -> Seq<u64> {
        state(Policy::LRU, self.associativity as nat, self.history@, self.history@.len() as int)
    }

    /// The lines hold exactly the abstract LRU list (most recently used first, as ordered
    /// by `last_access`, with no access later than `now`), and the set's miss counter is
    /// the abstract LRU's misses on its history.
    pub open spec fn tracks_lru(&self, now: u64) -> bool {
        &&& lru_matches(self.lines@, self.lru_order(), now)
        &&& self.miss_count == faults(Policy::LRU, self.associativity as nat, self.history@)
        &&& self.hit_count + self.miss_count == self.history@.len()
    }

}

/// Number of valid lines among the first `n`.
pub open spec fn count_valid(lines: Seq<CacheLine>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { count_valid(lines, n - 1) + if lines[n - 1].valid { 1nat } else { 0nat } }
}

/// `l` lists the tags of the valid lines, each once, most recently used first,
/// none used after `now`.
pub open spec fn lru_matches(lines: Seq<CacheLine>, l: Seq<u64>, now: u64) -> bool {
    &&& l.no_duplicates()
    &&& l.len() == count_valid(lines, lines.len() as int)
    &&& (forall|w: int| #![trigger lines[w]] 0 <= w < lines.len() && lines[w].valid
            ==> l.contains(lines[w].tag) && lines[w].last_access <= now)
    &&& (forall|i: int| #![trigger l[i]] 0 <= i < l.len() ==> holds_tag(lines, l[i]))
    &&& (forall|i1: int, i2: int, w1: int, w2: int| #![trigger l[i1], l[i2], lines[w1], lines[w2]]
            0 <= i1 < i2 < l.len() && 0 <= w1 < lines.len() && 0 <= w2 < lines.len()
            && lines[w1].valid && lines[w2].valid && lines[w1].tag == l[i1] && lines[w2].tag == l[i2]
            ==> lines[w1].last_access > lines[w2].last_access)
}

/// Some valid line holds tag `t`.
pub open spec fn holds_tag(lines: Seq<CacheLine>, t: u64) -> bool {
    exists|w: int| #![trigger lines[w]] 0 <= w < lines.len() && lines[w].valid && lines[w].tag == t
}

/// No two valid lines hold the same tag (the cache's `unique_lines`, within one set).
pub open spec fn unique_valid_tags(lines: Seq<CacheLine>) -> bool {
    forall|w1: int, w2: int| #![trigger lines[w1], lines[w2]]
        0 <= w1 < lines.len() && 0 <= w2 < lines.len() && w1 != w2 && lines[w1].valid && lines[w2].valid
        ==> lines[w1].tag != lines[w2].tag
}

proof fn lemma_count_valid_none(lines: Seq<CacheLine>, n: int)
    requires 0 <= n <= lines.len(), forall|w: int| 0 <= w < n ==> !(#[trigger] lines[w]).valid,
    ensures count_valid(lines, n) == 0,
    decreases n,
{
    if n > 0 { lemma_count_valid_none(lines, n - 1); }
}

/// `n` lines are all valid exactly when `n` of them are.
proof fn lemma_count_valid_bound(lines: Seq<CacheLine>, n: int)
    requires 0 <= n <= lines.len(),
    ensures
        count_valid(lines, n) <= n,
        count_valid(lines, n) == n <==> forall|w: int| 0 <= w < n ==> (#[trigger] lines[w]).valid,
    decreases n,
{
    if n > 0 { lemma_count_valid_bound(lines, n - 1); }
}

proof fn lemma_count_valid_update(lines: Seq<CacheLine>, w: int, x: CacheLine, n: int)
    requires 0 <= w < lines.len(), 0 <= n <= lines.len(),
    ensures
        count_valid(lines.update(w, x), n) + (if w < n && lines[w].valid { 1int } else { 0 })
            == count_valid(lines, n) + (if w < n && x.valid { 1int } else { 0 }),
    decreases n,
{
    if n > 0 { lemma_count_valid_update(lines, w, x, n - 1); }
}

proof fn lemma_count_valid_frame(lines: Seq<CacheLine>, lines2: Seq<CacheLine>, n: int)
    requires
        0 <= n <= lines.len(),
        lines2.len() == lines.len(),
        forall|w: int| 0 <= w < lines.len() ==> (#[trigger] lines2[w]).valid == lines[w].valid,
    ensures count_valid(lines2, n) == count_valid(lines, n),
    decreases n,
{
    if n > 0 { lemma_count_valid_frame(lines, lines2, n - 1); }
}

/// Only valid bits, tags and access times matter, and `now` can only grow.
pub proof fn lemma_lru_matches_frame(lines: Seq<CacheLine>, lines2: Seq<CacheLine>, l: Seq<u64>, now: u64, now2: u64)
    requires
        lru_matches(lines, l, now),
        now <= now2,
        lines2.len() == lines.len(),
        forall|w: int| #![trigger lines2[w]] 0 <= w < lines.len() ==> {
            &&& lines2[w].valid == lines[w].valid
            &&& lines2[w].tag == lines[w].tag
            &&& lines2[w].last_access == lines[w].last_access
        },
    ensures lru_matches(lines2, l, now2),
{
    lemma_count_valid_frame(lines, lines2, lines.len() as int);
    assert forall|i: int| #![trigger l[i]] 0 <= i < l.len()
        implies holds_tag(lines2, l[i])
    by {
        assert(l[i] == l[i]);   // put l[i] in the context so the listed-tag clause fires
        let w = choose|w: int| #![trigger lines[w]] 0 <= w < lines.len() && lines[w].valid && lines[w].tag == l[i];
        assert(0 <= w < lines2.len() && lines2[w].valid && lines2[w].tag == l[i]);
    }
    assert forall|i1: int, i2: int, w1: int, w2: int| #![trigger l[i1], l[i2], lines2[w1], lines2[w2]]
        0 <= i1 < i2 < l.len() && 0 <= w1 < lines2.len() && 0 <= w2 < lines2.len()
        && lines2[w1].valid && lines2[w2].valid && lines2[w1].tag == l[i1] && lines2[w2].tag == l[i2]
        implies lines2[w1].last_access > lines2[w2].last_access
    by { assert(lines[w1].valid && lines[w2].valid && l[i1] == l[i1] && l[i2] == l[i2]); }
}

/// A hit on way `w`, which then gets access time `ts`: LRU moves its tag to the front.
pub proof fn lemma_lru_hit(lines: Seq<CacheLine>, l: Seq<u64>, now: u64, ts: u64, w: int, line2: CacheLine)
    requires
        lru_matches(lines, l, now),
        unique_valid_tags(lines),
        now < ts,
        0 <= w < lines.len(),
        lines[w].valid,
        line2.valid,
        line2.tag == lines[w].tag,
        line2.last_access == ts,
    ensures
        l.contains(lines[w].tag),
        lru_matches(lines.update(w, line2), state_step_lru(lines.len() as nat, l, lines[w].tag), ts),
{
    let x = lines[w].tag;
    let lines2 = lines.update(w, line2);
    l.index_of_first_ensures(x);
    let i = match l.index_of_first(x) { Some(i) => i, None => -1 };
    assert(0 <= i < l.len() && l[i] == x);
    l.remove_ensures(i);
    let r = l.remove(i);
    let l2 = seq![x] + r;
    assert(l2 == state_step_lru(lines.len() as nat, l, x));
    let g = |j: int| if j < i { j } else { j + 1 };
    assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] == l[g(j)] && 0 <= g(j) < l.len() && r[j] != x by {
        assert(g(j) != i);
    }
    // the way holding a tag other than x is not w
    assert forall|w2: int| 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag != x implies w2 != w by {}
    assert forall|w2: int| 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == x implies w2 == w by {
        if w2 != w { assert(lines[w2].tag != lines[w].tag); }
    }
    // no duplicates
    assert forall|a: int, b: int| 0 <= a < l2.len() && 0 <= b < l2.len() && a != b implies l2[a] != l2[b] by {
        if a > 0 && b > 0 { assert(r[a - 1] == l[g(a - 1)] && r[b - 1] == l[g(b - 1)]); }
        else if a > 0 { assert(r[a - 1] != x); }
        else { assert(r[b - 1] != x); }
    }
    // count: a valid line stayed valid
    lemma_count_valid_update(lines, w, line2, lines.len() as int);
    // every valid line's tag is listed
    assert forall|w2: int| #![trigger lines2[w2]] 0 <= w2 < lines2.len() && lines2[w2].valid
        implies l2.contains(lines2[w2].tag) && lines2[w2].last_access <= ts
    by {
        if w2 == w {
            assert(l2[0] == x);
        } else {
            let t = lines[w2].tag;
            assert(lines[w2] == lines2[w2]);
            let j = choose|j: int| 0 <= j < l.len() && l[j] == t;
            assert(j != i);
            let jr = if j < i { j } else { j - 1 };
            assert(r[jr] == l[g(jr)]);
            assert(l2[jr + 1] == t);
        }
    }
    // every listed tag has a valid line
    assert forall|a: int| #![trigger l2[a]] 0 <= a < l2.len()
        implies holds_tag(lines2, l2[a])
    by {
        if a == 0 {
            assert(lines2[w].valid && lines2[w].tag == l2[0]);
        } else {
            assert(r[a - 1] == l[g(a - 1)]);
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[g(a - 1)];
            assert(lines2[w2] == lines[w2]);
        }
    }
    // order
    assert forall|a: int, b: int, w1: int, w2: int| #![trigger l2[a], l2[b], lines2[w1], lines2[w2]]
        0 <= a < b < l2.len() && 0 <= w1 < lines2.len() && 0 <= w2 < lines2.len()
        && lines2[w1].valid && lines2[w2].valid && lines2[w1].tag == l2[a] && lines2[w2].tag == l2[b]
        implies lines2[w1].last_access > lines2[w2].last_access
    by {
        assert(r[b - 1] == l[g(b - 1)]);
        assert(w2 != w);
        assert(lines2[w2] == lines[w2]);
        if a == 0 {
            assert(lines2[w2].last_access <= now);
            if w1 != w { assert(lines2[w1] == lines[w1]); assert(lines[w1].tag == x); }
        } else {
            assert(r[a - 1] == l[g(a - 1)]);
            assert(w1 != w);
            assert(lines2[w1] == lines[w1]);
            assert(lines[w1].last_access > lines[w2].last_access) by {
                assert(l[g(a - 1)] == l[g(a - 1)] && l[g(b - 1)] == l[g(b - 1)]);
            }
        }
    }
}

/// LRU's step, specialised (so callers needn't unfold `step`).
pub open spec fn state_step_lru(k: nat, l: Seq<u64>, x: u64) -> Seq<u64> {
    crate::paging::step(Policy::LRU, k, l, x)
}

/// A miss filled into a free (invalid) way: LRU puts the tag in front of the rest.
pub proof fn lemma_lru_fill_free(lines: Seq<CacheLine>, l: Seq<u64>, now: u64, ts: u64, w: int, x: u64, line2: CacheLine)
    requires
        lru_matches(lines, l, now),
        now < ts,
        0 <= w < lines.len(),
        !lines[w].valid,
        forall|w2: int| 0 <= w2 < lines.len() ==> !(#[trigger] lines[w2]).is_hit(x),
        line2.valid,
        line2.tag == x,
        line2.last_access == ts,
    ensures
        !l.contains(x),
        state_step_lru(lines.len() as nat, l, x) == seq![x] + l,
        lru_matches(lines.update(w, line2), seq![x] + l, ts),
{
    let lines2 = lines.update(w, line2);
    let l2 = seq![x] + l;
    assert(!l.contains(x)) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < l.len() && l[i] == x;
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[i];
            assert(lines[w2].is_hit(x));
        }
    }
    lemma_count_valid_bound(lines, lines.len() as int);
    lemma_count_valid_update(lines, w, line2, lines.len() as int);
    assert(l.len() < lines.len());
    assert forall|a: int, b: int| 0 <= a < l2.len() && 0 <= b < l2.len() && a != b implies l2[a] != l2[b] by {
        if a > 0 && b > 0 { assert(l2[a] == l[a - 1] && l2[b] == l[b - 1]); }
        else if a > 0 { assert(l.contains(l2[a])); }
        else { assert(l.contains(l2[b])); }
    }
    assert forall|w2: int| #![trigger lines2[w2]] 0 <= w2 < lines2.len() && lines2[w2].valid
        implies l2.contains(lines2[w2].tag) && lines2[w2].last_access <= ts
    by {
        if w2 == w {
            assert(l2[0] == x);
        } else {
            assert(lines2[w2] == lines[w2]);
            let j = choose|j: int| 0 <= j < l.len() && l[j] == lines[w2].tag;
            assert(l2[j + 1] == lines[w2].tag);
        }
    }
    assert forall|a: int| #![trigger l2[a]] 0 <= a < l2.len()
        implies holds_tag(lines2, l2[a])
    by {
        if a == 0 {
            assert(lines2[w].valid && lines2[w].tag == l2[0]);
        } else {
            assert(l2[a] == l[a - 1]);
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[a - 1];
            assert(lines2[w2] == lines[w2]);
        }
    }
    assert forall|a: int, b: int, w1: int, w2: int| #![trigger l2[a], l2[b], lines2[w1], lines2[w2]]
        0 <= a < b < l2.len() && 0 <= w1 < lines2.len() && 0 <= w2 < lines2.len()
        && lines2[w1].valid && lines2[w2].valid && lines2[w1].tag == l2[a] && lines2[w2].tag == l2[b]
        implies lines2[w1].last_access > lines2[w2].last_access
    by {
        assert(l2[b] == l[b - 1]);
        assert(w2 != w);
        assert(lines2[w2] == lines[w2]);
        if a == 0 {
            if w1 != w { assert(lines2[w1] == lines[w1]); assert(lines[w1].is_hit(x)); }
        } else {
            assert(l2[a] == l[a - 1]);
            if w1 == w { assert(l.contains(x)); }
            assert(lines2[w1] == lines[w1]);
            assert(l[a - 1] == l[a - 1] && l[b - 1] == l[b - 1]);
        }
    }
}

/// A miss with every way valid, evicting the way `v` with the oldest access time:
/// that way holds the back of the LRU list, which LRU drops.
#[verifier::rlimit(40)]
pub proof fn lemma_lru_fill_victim(lines: Seq<CacheLine>, l: Seq<u64>, now: u64, ts: u64, v: int, x: u64, line2: CacheLine)
    requires
        lru_matches(lines, l, now),
        unique_valid_tags(lines),
        now < ts,
        0 <= v < lines.len(),
        forall|w2: int| 0 <= w2 < lines.len() ==> (#[trigger] lines[w2]).valid,
        forall|w2: int| 0 <= w2 < lines.len() ==> lines[v].last_access <= (#[trigger] lines[w2]).last_access,
        forall|w2: int| 0 <= w2 < lines.len() ==> !(#[trigger] lines[w2]).is_hit(x),
        line2.valid,
        line2.tag == x,
        line2.last_access == ts,
    ensures
        !l.contains(x),
        state_step_lru(lines.len() as nat, l, x) == seq![x] + l.drop_last(),
        lru_matches(lines.update(v, line2), seq![x] + l.drop_last(), ts),
{
    let lines2 = lines.update(v, line2);
    let n = l.len() as int;
    assert(!l.contains(x)) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < l.len() && l[i] == x;
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[i];
            assert(lines[w2].is_hit(x));
        }
    }
    lemma_count_valid_bound(lines, lines.len() as int);
    lemma_count_valid_update(lines, v, line2, lines.len() as int);
    assert(n == lines.len());
    let d = l.drop_last();
    let l2 = seq![x] + d;
    // the victim holds the back of the list
    let tv = lines[v].tag;
    let iv = choose|i: int| 0 <= i < l.len() && l[i] == tv;
    assert(iv == n - 1) by {
        if iv < n - 1 {
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[n - 1];
            assert(lines[v].last_access > lines[w2].last_access) by {
                assert(l[iv] == l[iv] && l[n - 1] == l[n - 1]);
            }
        }
    }
    assert forall|j: int| 0 <= j < d.len() implies #[trigger] d[j] == l[j] && d[j] != tv by {}
    assert forall|a: int, b: int| 0 <= a < l2.len() && 0 <= b < l2.len() && a != b implies l2[a] != l2[b] by {
        if a > 0 && b > 0 { assert(l2[a] == l[a - 1] && l2[b] == l[b - 1]); }
        else if a > 0 { assert(l.contains(l2[a])); }
        else { assert(l.contains(l2[b])); }
    }
    assert forall|w2: int| #![trigger lines2[w2]] 0 <= w2 < lines2.len() && lines2[w2].valid
        implies l2.contains(lines2[w2].tag) && lines2[w2].last_access <= ts
    by {
        if w2 == v {
            assert(l2[0] == x);
        } else {
            assert(lines2[w2] == lines[w2]);
            assert(lines[w2].tag != tv);
            let j = choose|j: int| 0 <= j < l.len() && l[j] == lines[w2].tag;
            assert(j != n - 1);
            assert(l2[j + 1] == lines[w2].tag);
        }
    }
    assert forall|a: int| #![trigger l2[a]] 0 <= a < l2.len()
        implies holds_tag(lines2, l2[a])
    by {
        if a == 0 {
            assert(lines2[v].valid && lines2[v].tag == l2[0]);
        } else {
            assert(l2[a] == l[a - 1]);
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[a - 1];
            assert(w2 != v);
            assert(lines2[w2] == lines[w2]);
        }
    }
    assert forall|a: int, b: int, w1: int, w2: int| #![trigger l2[a], l2[b], lines2[w1], lines2[w2]]
        0 <= a < b < l2.len() && 0 <= w1 < lines2.len() && 0 <= w2 < lines2.len()
        && lines2[w1].valid && lines2[w2].valid && lines2[w1].tag == l2[a] && lines2[w2].tag == l2[b]
        implies lines2[w1].last_access > lines2[w2].last_access
    by {
        assert(l2[b] == l[b - 1]);
        assert(w2 != v);
        assert(lines2[w2] == lines[w2]);
        if a == 0 {
            if w1 != v { assert(lines2[w1] == lines[w1]); assert(lines[w1].is_hit(x)); }
        } else {
            assert(l2[a] == l[a - 1]);
            if w1 == v { assert(l.contains(x)); }
            assert(lines2[w1] == lines[w1]);
            assert(l[a - 1] == l[a - 1] && l[b - 1] == l[b - 1]);
        }
    }
}

// -------------------------------------------------------------------------------------
// Refinement: with MRU, a set behaves like the abstract MRU list of `paging.rs`.
// MRU's list is ordered by recency exactly like LRU's, so the relation is `lru_matches`;
// only the victim differs.
// -------------------------------------------------------------------------------------

impl CacheSet {
    /// The abstract MRU list after this set's lookups so far.
    pub open spec fn mru_order(&self) -> Seq<u64> {
        state(Policy::MRU, self.associativity as nat, self.history@, self.history@.len() as int)
    }

    /// The lines hold exactly the abstract MRU list, most recently used first as ordered by
    /// `last_access`, and the set's miss counter is the abstract MRU's misses.
    pub open spec fn tracks_mru(&self, now: u64) -> bool {
        &&& lru_matches(self.lines@, self.mru_order(), now)
        &&& self.miss_count == faults(Policy::MRU, self.associativity as nat, self.history@)
        &&& self.hit_count + self.miss_count == self.history@.len()
    }
}

pub open spec fn state_step_mru(k: nat, l: Seq<u64>, x: u64) -> Seq<u64> {
    crate::paging::step(Policy::MRU, k, l, x)
}

/// A miss with every way valid, evicting the way `v` with the newest access time:
/// that way holds the front of the list, which MRU drops.
#[verifier::rlimit(40)]
pub proof fn lemma_mru_fill_victim(lines: Seq<CacheLine>, l: Seq<u64>, now: u64, ts: u64, v: int, x: u64, line2: CacheLine)
    requires
        lru_matches(lines, l, now),
        unique_valid_tags(lines),
        now < ts,
        0 <= v < lines.len(),
        forall|w2: int| 0 <= w2 < lines.len() ==> (#[trigger] lines[w2]).valid,
        forall|w2: int| 0 <= w2 < lines.len() ==> (#[trigger] lines[w2]).last_access <= lines[v].last_access,
        forall|w2: int| 0 <= w2 < lines.len() ==> !(#[trigger] lines[w2]).is_hit(x),
        line2.valid,
        line2.tag == x,
        line2.last_access == ts,
    ensures
        !l.contains(x),
        state_step_mru(lines.len() as nat, l, x) == seq![x] + l.drop_first(),
        lru_matches(lines.update(v, line2), seq![x] + l.drop_first(), ts),
{
    let lines2 = lines.update(v, line2);
    let n = l.len() as int;
    assert(!l.contains(x)) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < l.len() && l[i] == x;
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[i];
            assert(lines[w2].is_hit(x));
        }
    }
    lemma_count_valid_bound(lines, lines.len() as int);
    lemma_count_valid_update(lines, v, line2, lines.len() as int);
    assert(n == lines.len());
    let d = l.drop_first();
    let l2 = seq![x] + d;
    // the victim holds the front of the list
    let tv = lines[v].tag;
    let iv = choose|i: int| 0 <= i < l.len() && l[i] == tv;
    assert(iv == 0) by {
        if iv > 0 {
            let w0 = choose|w0: int| #![trigger lines[w0]] 0 <= w0 < lines.len() && lines[w0].valid && lines[w0].tag == l[0];
            assert(lines[w0].last_access > lines[v].last_access) by {
                assert(l[0] == l[0] && l[iv] == l[iv]);
            }
        }
    }
    assert forall|j: int| 0 <= j < d.len() implies #[trigger] d[j] == l[j + 1] && d[j] != tv by {}
    assert forall|a: int, b: int| 0 <= a < l2.len() && 0 <= b < l2.len() && a != b implies l2[a] != l2[b] by {
        if a > 0 && b > 0 { assert(l2[a] == l[a] && l2[b] == l[b]); }
        else if a > 0 { assert(l.contains(l2[a])); }
        else { assert(l.contains(l2[b])); }
    }
    assert forall|w2: int| #![trigger lines2[w2]] 0 <= w2 < lines2.len() && lines2[w2].valid
        implies l2.contains(lines2[w2].tag) && lines2[w2].last_access <= ts
    by {
        if w2 == v {
            assert(l2[0] == x);
        } else {
            assert(lines2[w2] == lines[w2]);
            assert(lines[w2].tag != tv);
            let j = choose|j: int| 0 <= j < l.len() && l[j] == lines[w2].tag;
            assert(j != 0);
            assert(l2[j] == lines[w2].tag);
        }
    }
    assert forall|a: int| #![trigger l2[a]] 0 <= a < l2.len()
        implies holds_tag(lines2, l2[a])
    by {
        if a == 0 {
            assert(lines2[v].valid && lines2[v].tag == l2[0]);
        } else {
            assert(l2[a] == l[a]);
            let w2 = choose|w2: int| #![trigger lines[w2]] 0 <= w2 < lines.len() && lines[w2].valid && lines[w2].tag == l[a];
            assert(w2 != v);
            assert(lines2[w2] == lines[w2]);
        }
    }
    assert forall|a: int, b: int, w1: int, w2: int| #![trigger l2[a], l2[b], lines2[w1], lines2[w2]]
        0 <= a < b < l2.len() && 0 <= w1 < lines2.len() && 0 <= w2 < lines2.len()
        && lines2[w1].valid && lines2[w2].valid && lines2[w1].tag == l2[a] && lines2[w2].tag == l2[b]
        implies lines2[w1].last_access > lines2[w2].last_access
    by {
        assert(l2[b] == l[b]);
        assert(w2 != v);
        assert(lines2[w2] == lines[w2]);
        if a == 0 {
            if w1 != v { assert(lines2[w1] == lines[w1]); assert(lines[w1].is_hit(x)); }
        } else {
            assert(l2[a] == l[a]);
            if w1 == v { assert(l.contains(x)); }
            assert(lines2[w1] == lines[w1]);
            assert(l[a] == l[a] && l[b] == l[b]);
        }
    }
}

// -------------------------------------------------------------------------------------
// Refinement: with FIFO, a set behaves like the abstract FIFO list of `paging.rs`
// -------------------------------------------------------------------------------------

impl CacheSet {
    /// The abstract FIFO list after this set's lookups so far.
    pub open spec fn fifo_order(&self) -> Seq<u64> {
        state(Policy::FIFO, self.associativity as nat, self.history@, self.history@.len() as int)
    }

    /// The lines hold exactly the abstract FIFO list, in insertion order starting at
    /// `fifo_index`, and the set's miss counter is the abstract FIFO's misses.
    pub open spec fn tracks_fifo(&self) -> bool {
        &&& fifo_matches(self.lines@, self.fifo_order(), self.fifo_index as int)
        &&& self.miss_count == faults(Policy::FIFO, self.associativity as nat, self.history@)
        &&& self.hit_count + self.miss_count == self.history@.len()
    }
}

/// Index in the FIFO list (newest first) of the tag held by way `w`, when the list has
/// `n` entries and `f` is the way of the oldest one. Ways `f, f+1, ...` (wrapping)
/// hold the entries from oldest to newest.
pub open spec fn fifo_pos(f: int, n: int, w: int) -> int {
    if w < f { f - 1 - w } else { f + n - 1 - w }
}

/// The way holding list index `i`: the inverse of `fifo_pos`.
pub open spec fn fifo_way(f: int, n: int, i: int) -> int {
    if i < f { f - 1 - i } else { f + n - 1 - i }
}

/// Ways `0 .. l.len()` are valid and the rest are not (the set fills in way order and
/// never empties); until the set is full the pointer stays at 0; way `w` holds
/// `l[fifo_pos(f, l.len(), w)]`.
pub open spec fn fifo_matches(lines: Seq<CacheLine>, l: Seq<u64>, f: int) -> bool {
    &&& l.len() <= lines.len()
    &&& 0 <= f < lines.len()
    &&& (l.len() < lines.len() ==> f == 0)
    &&& forall|w: int| #![trigger lines[w]] 0 <= w < lines.len() ==> (lines[w].valid <==> w < l.len())
    &&& forall|w: int| #![trigger lines[w]] 0 <= w < l.len() ==> lines[w].tag == l[fifo_pos(f, l.len() as int, w)]
}

/// The abstract list holds `x` exactly when some line hits on it.
pub proof fn lemma_fifo_contains(lines: Seq<CacheLine>, l: Seq<u64>, f: int, x: u64)
    requires fifo_matches(lines, l, f),
    ensures
        l.contains(x) <==> exists|w: int| 0 <= w < lines.len() && (#[trigger] lines[w]).is_hit(x),
{
    let n = l.len() as int;
    if l.contains(x) {
        let i = choose|i: int| 0 <= i < n && l[i] == x;
        let w = fifo_way(f, n, i);
        assert(0 <= w < n && fifo_pos(f, n, w) == i);
        assert(lines[w].is_hit(x));
    }
    if exists|w: int| 0 <= w < lines.len() && (#[trigger] lines[w]).is_hit(x) {
        let w = choose|w: int| 0 <= w < lines.len() && (#[trigger] lines[w]).is_hit(x);
        let i = fifo_pos(f, n, w);
        assert(0 <= i < n && l[i] == x);
    }
}

/// Only valid bits and tags matter.
pub proof fn lemma_fifo_matches_frame(lines: Seq<CacheLine>, lines2: Seq<CacheLine>, l: Seq<u64>, f: int)
    requires
        fifo_matches(lines, l, f),
        lines2.len() == lines.len(),
        forall|w: int| #![trigger lines2[w]] 0 <= w < lines.len() ==> {
            &&& lines2[w].valid == lines[w].valid
            &&& lines2[w].tag == lines[w].tag
        },
    ensures fifo_matches(lines2, l, f),
{
    assert forall|w: int| #![trigger lines2[w]] 0 <= w < l.len()
        implies lines2[w].tag == l[fifo_pos(f, l.len() as int, w)]
    by { assert(lines[w].tag == l[fifo_pos(f, l.len() as int, w)]); }
}

/// A miss filled into the way `choose_victim` picks (the first invalid way if there is
/// one, else the way at the pointer, which then advances): FIFO inserts the tag at the
/// front, dropping the oldest entry if full.
pub proof fn lemma_fifo_fill(lines: Seq<CacheLine>, l: Seq<u64>, f: int, f2: int, v: int, x: u64, line2: CacheLine)
    requires
        fifo_matches(lines, l, f),
        0 <= v < lines.len(),
        forall|w: int| 0 <= w < lines.len() ==> !(#[trigger] lines[w]).is_hit(x),
        (exists|w: int| 0 <= w < lines.len() && !(#[trigger] lines[w]).valid) ==> {
            &&& !lines[v].valid
            &&& forall|w: int| 0 <= w < v ==> (#[trigger] lines[w]).valid
            &&& f2 == f
        },
        !(exists|w: int| 0 <= w < lines.len() && !(#[trigger] lines[w]).valid) ==> {
            &&& v == f
            &&& f2 == (f + 1) % (lines.len() as int)
        },
        line2.valid,
        line2.tag == x,
    ensures
        !l.contains(x),
        fifo_matches(lines.update(v, line2), crate::paging::step(Policy::FIFO, lines.len() as nat, l, x), f2),
{
    let k = lines.len() as int;
    let n = l.len() as int;
    let lines2 = lines.update(v, line2);
    lemma_fifo_contains(lines, l, f, x);
    if n < k {
        // the first invalid way is way n
        assert(!lines[n].valid);
        assert(v == n) by {
            if v < n { assert(lines[v].valid); }
            if v > n { assert(lines[n].valid); }
        }
        let l2 = seq![x] + l;
        assert(crate::paging::step(Policy::FIFO, k as nat, l, x) == l2);
        assert(f == 0 && f2 == 0);
        assert forall|w: int| #![trigger lines2[w]] 0 <= w < l2.len()
            implies lines2[w].tag == l2[fifo_pos(f2, l2.len() as int, w)]
        by {
            if w < n { assert(lines[w].tag == l[fifo_pos(f, n, w)]); }
        }
    } else {
        // full: no invalid way, so the victim is the pointer's
        assert(!(exists|w: int| 0 <= w < lines.len() && !(#[trigger] lines[w]).valid)) by {
            if exists|w: int| 0 <= w < lines.len() && !(#[trigger] lines[w]).valid {
                let w = choose|w: int| 0 <= w < lines.len() && !(#[trigger] lines[w]).valid;
                assert(lines[w].valid);
            }
        }
        let l2 = seq![x] + l.drop_last();
        assert(crate::paging::step(Policy::FIFO, k as nat, l, x) == l2);
        if f + 1 < k {
            assert(f2 == f + 1) by { vstd::arithmetic::div_mod::lemma_small_mod((f + 1) as nat, k as nat); }
        } else {
            assert(f2 == 0) by { vstd::arithmetic::div_mod::lemma_mod_self_0(k); }
        }
        assert forall|w: int| #![trigger lines2[w]] 0 <= w < l2.len()
            implies lines2[w].tag == l2[fifo_pos(f2, l2.len() as int, w)]
        by {
            if w != v {
                assert(lines[w].tag == l[fifo_pos(f, n, w)]);
                assert(fifo_pos(f2, k, w) == fifo_pos(f, k, w) + 1);
            }
        }
    }
}

}

impl CacheSet {
    

    
    // /// Find LRU (Least Recently Used) victim
    // fn find_lru_victim(&self) -> usize {
    //     let mut lru_idx = 0;
    //     let mut oldest_time = self.lines[0].last_access;
        
    //     for (i, line) in self.lines.iter().enumerate() {
    //         if line.last_access < oldest_time {
    //             oldest_time = line.last_access;
    //             lru_idx = i;
    //         }
    //     }
        
    //     lru_idx
    // }
    

    
    /// Get hit rate for this set
    pub fn hit_rate(&self) -> f64 {
        if self.access_count == 0 {
            0.0
        } else {
            self.hit_count as f64 / self.access_count as f64
        }
    }
    
    /// Check if this set is full (all lines valid)
    pub fn is_full(&self) -> bool {
        self.lines.iter().all(|line| line.valid)
    }
    
    /// Get the number of valid lines in this set
    pub fn valid_lines(&self) -> usize {
        self.lines.iter().filter(|line| line.valid).count()
    }
}

// Competitiveness harness: LRU and FIFO with twice the cache stay within the
// proven bound of the optimal offline policy (OPT, Belady: evict the line
// whose next use is farthest in the future).
//
// Property (Sleator & Tarjan 1985): for any request sequence, an LRU or FIFO
// cache with k lines misses at most
//
//     k / (k - h + 1) * OPT_h + h
//
// times, where OPT_h is the number of misses of OPT with h lines.
// With k = 2h this is 2h / (h + 1) * OPT_h + h, which is below 2 * OPT_h + h,
// i.e. "2-competitive given twice the cache size". FIFO meets exactly the same
// bound as LRU, so both policies are checked against it.
//
// Each set of a set-associative cache is an independent paging problem, so
// the bound is checked per set: the simulator's set with k = 2h ways against
// an OPT model of the same set with h ways. Integer form of the check:
//
//     (h + 1) * misses_cache <= 2h * misses_opt + h * (h + 1)
//
// Only accesses that fill lines are used (access, read, write). Flushes are
// left out: the theorem is about demand paging, which has no flush.
//
// Input format
//   header (5 bytes):
//     [0] cache kind      0 = set-associative, 1 = fully associative
//     [1] log2(sets)      0..=3   (ignored by fully associative)
//     [2] h - 1           h = 1..=4 OPT lines per set; cache has k = 2h ways
//     [3] policy          0 = LRU, 1 = FIFO
//     [4] universe - 1    number of distinct lines requested, 1..=64
//   ops (1 byte each): bit 7 = write instead of read, bits 0..6 = line number
//     (taken modulo the universe). Sequences longer than MAX_OPS are cut.

use std::collections::HashMap;

use afl::fuzz;
use l1es::cache::Cache;
use l1es::cache_config::{CacheConfig, ReplacementPolicy};

const HEADER_LEN: usize = 5;
const MAX_OPS: usize = 1024;
const LINE: usize = 4;

/// Misses of Belady's optimal policy with `h` lines on one set's request sequence.
fn opt_misses(seq: &[u64], h: usize) -> u64 {
    // next[i] = index of the next request for the same line, or usize::MAX.
    let mut next = vec![usize::MAX; seq.len()];
    let mut seen: HashMap<u64, usize> = HashMap::new();
    for i in (0..seq.len()).rev() {
        if let Some(&j) = seen.get(&seq[i]) {
            next[i] = j;
        }
        seen.insert(seq[i], i);
    }

    let mut resident: Vec<(u64, usize)> = Vec::with_capacity(h); // (line, next use)
    let mut misses = 0;
    for (i, &line) in seq.iter().enumerate() {
        if let Some(slot) = resident.iter_mut().find(|(l, _)| *l == line) {
            slot.1 = next[i];
            continue;
        }
        misses += 1;
        if resident.len() == h {
            let far = (0..h).max_by_key(|&s| resident[s].1).unwrap();
            resident.swap_remove(far);
        }
        resident.push((line, next[i]));
    }
    misses
}

fn main() {
    fuzz!(|data: &[u8]| {
        if data.len() < HEADER_LEN {
            return;
        }
        let (h, ops) = data.split_at(HEADER_LEN);
        let fully = h[0] % 2 == 1;
        let sets = if fully { 1 } else { 1usize << (h[1] % 4) };
        let opt_ways = 1 + (h[2] % 4) as usize;
        let ways = 2 * opt_ways;
        let policy = if h[3] % 2 == 0 { ReplacementPolicy::LRU } else { ReplacementPolicy::FIFO };
        let universe = 1 + (h[4] % 64) as u64;

        let config = if fully {
            CacheConfig::fully_associative(ways * LINE, LINE, policy)
        } else {
            CacheConfig::set_associative(sets * ways * LINE, LINE, ways, policy)
        };
        let mut cache = Cache::from_config(config);
        assert_eq!((cache.num_sets, cache.associativity), (sets, ways), "unexpected geometry");

        let mut per_set_seq: Vec<Vec<u64>> = vec![Vec::new(); sets];
        let mut per_set_misses = vec![0u64; sets];

        for &op in ops.iter().take(MAX_OPS) {
            let line = (op & 0x7f) as u64 % universe;
            let addr = line * LINE as u64;
            let set = (line % sets as u64) as usize;
            let misses_before = cache.sets[set].miss_count;
            if op & 0x80 != 0 {
                cache.write(addr, op);
            } else {
                cache.read(addr);
            }
            per_set_misses[set] += cache.sets[set].miss_count - misses_before;
            per_set_seq[set].push(line);
        }

        let hh = opt_ways as u64;
        for set in 0..sets {
            let opt = opt_misses(&per_set_seq[set], opt_ways);
            let got = per_set_misses[set];
            assert!(
                (hh + 1) * got <= 2 * hh * opt + hh * (hh + 1),
                "set {set}: {policy:?} with {ways} ways missed {got} times, OPT with {opt_ways} ways \
                 missed {opt}; bound is 2h/(h+1)*OPT + h = {:.2}; requests: {:?}",
                2.0 * hh as f64 / (hh + 1) as f64 * opt as f64 + hh as f64,
                per_set_seq[set]
            );
        }
    });
}

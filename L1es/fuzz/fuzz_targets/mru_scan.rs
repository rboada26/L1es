// MRU-optimality harness: on a looping scan, MRU misses exactly as often as
// OPT (Belady: evict the line whose next use is farthest in the future).
//
// Property (paging.rs, `mru_is_opt_on_loop` / `mru_is_opt_on_file_scan`):
// if the requests cycle through n distinct lines in a fixed order, over and
// over (a "looping scan", e.g. reading a file of n contiguous lines in a
// loop), then an MRU cache with k lines has the same number of misses as
// OPT with k lines.
//
// Each set of a set-associative cache is an independent paging problem, and
// the requests that land in one set of a looping scan are themselves a
// looping scan, so the property is checked per set: misses of the
// simulator's MRU set == OPT misses with the same number of ways.
//
// Input format
//   header (8 bytes):
//     [0] cache kind      0 = set-associative, 1 = fully associative
//     [1] log2(sets)      0..=3   (ignored by fully associative)
//     [2] ways - 1        k = 1..=8
//     [3] n - 1           n = 1..=64 distinct lines in the loop
//     [4..6] len (u16 LE) total requests, 0..=MAX_LEN
//     [6] op mix          selects read / write / access per request
//     [7] log2(line size) 0..=6 (1..=64 bytes)
//   rest: the loop's line numbers, one byte each (duplicates skipped). If fewer
//     than n distinct bytes are given, the loop is completed with the lowest
//     unused line numbers, so an empty tail gives the file scan 0, 1, ..., n-1.

use std::collections::HashMap;

use afl::fuzz;
use l1es::cache::Cache;
use l1es::cache_config::{CacheConfig, ReplacementPolicy};

const HEADER_LEN: usize = 8;
const MAX_LEN: usize = 2048;

/// Misses of Belady's optimal policy with `k` lines on one set's request sequence.
fn opt_misses(seq: &[u64], k: usize) -> u64 {
    let mut next = vec![usize::MAX; seq.len()];
    let mut seen: HashMap<u64, usize> = HashMap::new();
    for i in (0..seq.len()).rev() {
        if let Some(&j) = seen.get(&seq[i]) {
            next[i] = j;
        }
        seen.insert(seq[i], i);
    }
    let mut resident: Vec<(u64, usize)> = Vec::with_capacity(k); // (line, next use)
    let mut misses = 0;
    for (i, &line) in seq.iter().enumerate() {
        if let Some(slot) = resident.iter_mut().find(|(l, _)| *l == line) {
            slot.1 = next[i];
            continue;
        }
        misses += 1;
        if resident.len() == k {
            let far = (0..k).max_by_key(|&s| resident[s].1).unwrap();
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
        let (h, tail) = data.split_at(HEADER_LEN);
        let fully = h[0] % 2 == 1;
        let sets = if fully { 1 } else { 1usize << (h[1] % 4) };
        let ways = 1 + (h[2] % 8) as usize;
        let n = 1 + (h[3] % 64) as usize;
        let len = u16::from_le_bytes([h[4], h[5]]) as usize % (MAX_LEN + 1);
        let mix = h[6];
        let line_size = 1usize << (h[7] % 7);

        // The loop: n distinct line numbers.
        let mut lines: Vec<u64> = Vec::with_capacity(n);
        for &b in tail {
            if lines.len() == n {
                break;
            }
            if !lines.contains(&(b as u64)) {
                lines.push(b as u64);
            }
        }
        let mut next_free = 0u64;
        while lines.len() < n {
            if !lines.contains(&next_free) {
                lines.push(next_free);
            }
            next_free += 1;
        }

        let config = if fully {
            CacheConfig::fully_associative(ways * line_size, line_size, ReplacementPolicy::MRU)
        } else {
            CacheConfig::set_associative(sets * ways * line_size, line_size, ways, ReplacementPolicy::MRU)
        };
        let mut cache = Cache::from_config(config);
        assert_eq!((cache.num_sets, cache.associativity), (sets, ways), "unexpected geometry");

        let mut per_set_seq: Vec<Vec<u64>> = vec![Vec::new(); sets];
        let mut per_set_misses = vec![0u64; sets];
        for t in 0..len {
            let line = lines[t % n];
            let addr = line * line_size as u64;
            let set = (line % sets as u64) as usize;
            let before = cache.sets[set].miss_count;
            match (t as u8).wrapping_add(mix) % 3 {
                0 => { cache.read(addr); }
                1 => { cache.write(addr, t as u8); }
                _ => { cache.access(addr); }
            }
            per_set_misses[set] += cache.sets[set].miss_count - before;
            per_set_seq[set].push(line);
        }

        for set in 0..sets {
            let opt = opt_misses(&per_set_seq[set], ways);
            assert_eq!(
                per_set_misses[set], opt,
                "set {set}: MRU with {ways} ways missed {} times, OPT missed {opt}; \
                 loop of {n} lines {lines:?}, {len} requests",
                per_set_misses[set]
            );
        }
    });
}

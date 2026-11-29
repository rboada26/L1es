// LRU-correctness harness: the cache always evicts the least recently used line.
//
// Property: for any LRU cache configuration and any sequence of operations,
//   1. each access hits exactly when the reference model says the line is resident;
//   2. after every operation, the set of resident lines in the affected set
//      equals the reference model's (so every eviction chose the LRU line);
//   3. at the end, every set matches the model.
//
// Reference model, per set: a list of tags ordered least -> most recently used.
//   hit:   move the tag to the most-recent end
//   miss:  append the tag; if the set was full, first evict the least recent tag
//   flush: remove the tag
//   peek / preload: no change (they must not disturb replacement state)
//
// Set index and tag are computed from the address arithmetically
// (line = addr / line_size; set = line % sets; tag = line / sets),
// independently of the cache's own bit-slicing.
//
// Input format
//   header (12 bytes):
//     [0] cache kind      0 = direct-mapped, 1 = set-associative, 2 = fully associative
//     [1] log2(sets)      0..=3   (ignored by fully associative)
//     [2] ways            1..=8   (direct-mapped: always 1)
//     [3] log2(line size) 0..=6   (1..=64 bytes)
//     [4..12] base address (u64 LE); every op address is base + offset
//   ops (3 bytes each): [opcode, offset lo, offset hi]
//     0 read   1 write   2 access   3 flush   4 peek   5 preload (1 byte)
//
// Preloads are 1 byte so they never cross 2^64 (finding F1 in REPORT.md).

use afl::fuzz;
use l1es::cache::Cache;
use l1es::cache_config::{CacheConfig, ReplacementPolicy};

const HEADER_LEN: usize = 12;
const OP_LEN: usize = 3;

struct Geometry {
    sets: u64,
    ways: usize,
    line: u64,
}

impl Geometry {
    /// (set index, tag) of an address, from first principles.
    fn locate(&self, addr: u64) -> (usize, u64) {
        let line_no = addr / self.line;
        ((line_no % self.sets) as usize, line_no / self.sets)
    }
}

fn build(h: &[u8]) -> (Cache, Geometry) {
    let sets = 1usize << (h[1] % 4);
    let ways = 1 + (h[2] % 8) as usize;
    let line = 1usize << (h[3] % 7);
    let lru = ReplacementPolicy::LRU;
    let (config, g) = match h[0] % 3 {
        0 => (CacheConfig::direct_mapped(sets * line, line), Geometry { sets: sets as u64, ways: 1, line: line as u64 }),
        1 => (CacheConfig::set_associative(sets * ways * line, line, ways, lru), Geometry { sets: sets as u64, ways, line: line as u64 }),
        _ => (CacheConfig::fully_associative(ways * line, line, lru), Geometry { sets: 1, ways, line: line as u64 }),
    };
    (Cache::from_config(config), g)
}

/// Reference LRU model: per set, tags ordered least -> most recently used.
struct Model {
    sets: Vec<Vec<u64>>,
    ways: usize,
}

impl Model {
    /// Record an access; returns (hit, evicted tag).
    fn access(&mut self, set: usize, tag: u64) -> (bool, Option<u64>) {
        let order = &mut self.sets[set];
        if let Some(pos) = order.iter().position(|&t| t == tag) {
            order.remove(pos);
            order.push(tag);
            return (true, None);
        }
        let evicted = if order.len() == self.ways { Some(order.remove(0)) } else { None };
        order.push(tag);
        (false, evicted)
    }

    fn flush(&mut self, set: usize, tag: u64) {
        self.sets[set].retain(|&t| t != tag);
    }

    fn resident(&self, set: usize) -> Vec<u64> {
        let mut tags = self.sets[set].clone();
        tags.sort_unstable();
        tags
    }
}

fn cache_resident(cache: &Cache, set: usize) -> Vec<u64> {
    let mut tags: Vec<u64> = cache.sets[set].lines.iter().filter(|l| l.valid).map(|l| l.tag).collect();
    tags.sort_unstable();
    tags
}

fn main() {
    fuzz!(|data: &[u8]| {
        if data.len() < HEADER_LEN {
            return;
        }
        let (header, ops) = data.split_at(HEADER_LEN);
        let (mut cache, geo) = build(header);
        let base = u64::from_le_bytes(header[4..12].try_into().unwrap());
        let mut model = Model { sets: vec![Vec::new(); geo.sets as usize], ways: geo.ways };

        for (i, op) in ops.chunks_exact(OP_LEN).enumerate() {
            let addr = base.wrapping_add(u16::from_le_bytes([op[1], op[2]]) as u64);
            let (set, tag) = geo.locate(addr);
            let order_before = model.sets[set].clone();

            match op[0] % 6 {
                code @ 0..=2 => {
                    let hits_before = cache.sets[set].hit_count;
                    match code {
                        0 => { cache.read(addr); }
                        1 => { cache.write(addr, 0xAB); }
                        _ => { cache.access(addr); }
                    }
                    let hit = cache.sets[set].hit_count == hits_before + 1;
                    let (expected_hit, expected_victim) = model.access(set, tag);
                    assert_eq!(
                        hit, expected_hit,
                        "op {i}: addr 0x{addr:x} (set {set}, tag 0x{tag:x}): hit/miss differs; \
                         LRU order before (least -> most recent): {order_before:x?}"
                    );
                    assert_eq!(
                        cache_resident(&cache, set), model.resident(set),
                        "op {i}: addr 0x{addr:x} (set {set}, tag 0x{tag:x}): wrong line evicted; \
                         LRU order before: {order_before:x?}, expected victim: {expected_victim:x?}"
                    );
                }
                3 => {
                    cache.flush(addr);
                    model.flush(set, tag);
                    assert_eq!(
                        cache_resident(&cache, set), model.resident(set),
                        "op {i}: flush 0x{addr:x} (set {set}, tag 0x{tag:x})"
                    );
                }
                4 => {
                    cache.peek(addr);
                }
                _ => {
                    cache.preload(addr, &[0x5A]);
                }
            }
        }

        for set in 0..geo.sets as usize {
            assert_eq!(cache_resident(&cache, set), model.resident(set), "end: set {set} differs");
        }
    });
}

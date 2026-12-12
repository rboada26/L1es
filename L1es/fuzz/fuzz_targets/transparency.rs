// Transparency harness: the cache must be invisible to the program.
//
// Property: for any cache configuration and any sequence of operations,
// every value the program observes through the cache equals the value a
// flat memory with no cache would return. Caching may change timing, never
// data. After all lines are flushed, main memory alone must hold exactly
// the program's view (no lost or stale write-backs).
//
// Reference model: a byte map from address to value; unwritten bytes are 0.
//
// Input format
//   header (13 bytes):
//     [0] cache kind      0 = direct-mapped, 1 = set-associative, 2 = fully associative
//     [1] log2(sets)      0..=3   (ignored by fully associative)
//     [2] ways            1..=4   (set-associative only)
//     [3] log2(line size) 0..=6   (1..=64 bytes)
//     [4] replacement     0 = LRU, 1 = FIFO, 2 = Random, 3 = MRU
//     [5..13] base address (u64 LE); every op address is base + offset
//   ops (4 bytes each): [opcode, offset lo, offset hi, value]
//     0 read   1 write   2 flush   3 access   4 peek   5 preload
//
// Values are reduced modulo their range, so every input is valid.

use std::collections::BTreeMap;

use afl::fuzz;
use l1es::cache::Cache;
use l1es::cache_config::{CacheConfig, ReplacementPolicy};

const HEADER_LEN: usize = 13;
const MAX_PRELOAD: usize = 8;

fn build_cache(h: &[u8]) -> Cache {
    let sets = 1usize << (h[1] % 4);
    let ways = 1 + (h[2] % 4) as usize;
    let line = 1usize << (h[3] % 7);
    let policy = match h[4] % 4 {
        0 => ReplacementPolicy::LRU,
        1 => ReplacementPolicy::FIFO,
        2 => ReplacementPolicy::Random,
        _ => ReplacementPolicy::MRU,
    };
    let config = match h[0] % 3 {
        0 => CacheConfig::direct_mapped(sets * line, line),
        1 => CacheConfig::set_associative(sets * ways * line, line, ways, policy),
        _ => CacheConfig::fully_associative(ways * line, line, policy),
    };
    Cache::from_config(config)
}

/// Flat reference memory: what the program should see.
#[derive(Default)]
struct Reference(BTreeMap<u64, u8>);

impl Reference {
    fn get(&self, addr: u64) -> u8 {
        self.0.get(&addr).copied().unwrap_or(0)
    }
    fn set(&mut self, addr: u64, value: u8) {
        self.0.insert(addr, value);
    }
}

fn main() {
    fuzz!(|data: &[u8]| {
        if data.len() < HEADER_LEN {
            return;
        }
        let (header, ops) = data.split_at(HEADER_LEN);
        let mut cache = build_cache(header);
        let base = u64::from_le_bytes(header[5..13].try_into().unwrap());

        let mut model = Reference::default();
        let mut touched: Vec<u64> = Vec::new();

        for (i, op) in ops.chunks_exact(4).enumerate() {
            let addr = base.wrapping_add(u16::from_le_bytes([op[1], op[2]]) as u64);
            let value = op[3];
            touched.push(addr);

            match op[0] % 6 {
                0 => {
                    let (got, _) = cache.read(addr);
                    assert_eq!(got, model.get(addr), "op {i}: read 0x{addr:x}");
                }
                1 => {
                    cache.write(addr, value);
                    model.set(addr, value);
                }
                2 => {
                    cache.flush(addr);
                }
                3 => {
                    cache.access(addr);
                }
                4 => {
                    assert_eq!(cache.peek(addr), model.get(addr), "op {i}: peek 0x{addr:x}");
                }
                _ => {
                    // Initialise a short run of bytes: value, value+1, ...
                    let len = 1 + value as usize % MAX_PRELOAD;
                    let bytes: Vec<u8> = (0..len as u8).map(|k| value.wrapping_add(k)).collect();
                    cache.preload(addr, &bytes);
                    for (k, &b) in bytes.iter().enumerate() {
                        let a = addr.wrapping_add(k as u64);
                        model.set(a, b);
                        touched.push(a);
                    }
                }
            }
        }

        // Drain the cache: afterwards memory alone must match the model.
        for &addr in &touched {
            cache.flush(addr);
        }
        for &addr in &touched {
            assert_eq!(
                cache.memory.peek(addr),
                model.get(addr),
                "after flushing everything: memory 0x{addr:x}"
            );
        }
    });
}

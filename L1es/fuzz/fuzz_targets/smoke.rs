// Smoke-test harness: checks the AFL++ toolchain end to end.
//
// Interprets the input as a sequence of 4-byte cache operations and runs
// them on a small cache. It asserts nothing itself; it only fails on a panic
// (debug assertions, arithmetic overflow, out-of-bounds indexing).

use afl::fuzz;
use l1es::cache::Cache;

fn main() {
    fuzz!(|data: &[u8]| {
        // 4 sets x 2 ways x 16-byte lines: tiny, so evictions happen often.
        let mut cache = Cache::new(4, 2, 16);

        for op in data.chunks_exact(4) {
            // 16-bit addresses keep accesses inside a small range that
            // conflicts in the cache.
            let addr = u16::from_le_bytes([op[1], op[2]]) as u64;
            match op[0] % 4 {
                0 => { cache.read(addr); }
                1 => { cache.write(addr, op[3]); }
                2 => { cache.flush(addr); }
                _ => { cache.access(addr); }
            }
        }
    });
}

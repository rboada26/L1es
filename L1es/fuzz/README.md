# Fuzzing L1es with AFL++ (afl.rs)

Harnesses live in `fuzz_targets/`, seed inputs in `seeds/<harness>/`.

## One-time setup

```bash
# cargo-afl must match the `afl` version pinned in Cargo.toml (0.15.20).
# 0.15.20 is the newest release that installs on Rust 1.87.
cargo install cargo-afl --version 0.15.20 --locked
cargo afl config --build          # builds AFL++ (skip if already built)
```

## Before each fuzzing session (resets on reboot)

Ubuntu pipes core dumps to apport, which makes AFL++ report crashes as
timeouts. Send them straight to a file instead:

```bash
echo core | sudo tee /proc/sys/kernel/core_pattern
```

## Build and run

```bash
cd fuzz
cargo afl build                   # instrumented debug build (overflow checks on)
mkdir -p out
AFL_SKIP_CPUFREQ=1 cargo afl fuzz -i seeds/smoke -o out/smoke target/debug/smoke
```

Add `-V <seconds>` for a time-boxed run and `AFL_NO_UI=1` for plain-text output.
Results land in `out/<harness>/default/{crashes,hangs,queue}` and stats in
`fuzzer_stats`.

For longer campaigns run one main and several secondary instances sharing
an output directory (one per spare core):

```bash
cargo afl fuzz -M main -i seeds/transparency -o out/transparency target/debug/transparency
cargo afl fuzz -S s1   -i seeds/transparency -o out/transparency target/debug/transparency
```

## Reproducing a crash

Harness binaries run in AFL++ persistent mode; outside the fuzzer set
`AFL_FUZZER_LOOPCOUNT=1` so they process one input and exit (otherwise the
process stops itself waiting for the fuzzer):

```bash
AFL_FUZZER_LOOPCOUNT=1 target/debug/transparency < out/transparency/default/crashes/id:000000,...
```

## Harnesses

| Harness | What it checks |
|---------|----------------|
| `smoke` | Random read/write/flush/access sequences on a tiny cache; fails only on panics. Toolchain check. |
| `transparency` | **Transparency**: over random cache configurations (direct-mapped / set-associative / fully associative, 1–8 sets, 1–4 ways, 1–64 B lines, LRU/FIFO/Random/MRU) and random read/write/flush/access/peek/preload sequences, every value read through the cache equals a flat reference memory, and after flushing everything main memory alone matches it. Input format is documented at the top of the harness. |
| `lru` | **LRU correctness**: over random LRU cache configurations (1–8 sets, 1–8 ways, 1–64 B lines) and random read/write/access/flush/peek/preload sequences, every hit/miss and every eviction matches a reference least-to-most-recently-used list per set. |
| `fifo` | **FIFO correctness**: same as `lru` for FIFO caches, against a per-set queue in load order (hits don't reorder). Finds F2 (see REPORT.md). |
| `competitive` | **Competitiveness with OPT**: an LRU or FIFO cache with k = 2h ways per set misses at most 2h/(h+1) · OPT_h + h times per set (Sleator & Tarjan), where OPT_h is Belady's optimal policy with h ways, computed in the harness. Read/write sequences only (no flushes), 1–8 sets, h = 1–4, up to 64 distinct lines, up to 1024 requests. |
| `mru` | **MRU correctness**: same as `lru` for MRU caches; the reference list evicts the *most* recently used tag. |
| `mru_scan` | **MRU is optimal on looping scans**: requests cycle through n distinct lines (by default a file of contiguous lines, or any order the input gives) on an MRU cache with k ways; per set, MRU's misses must equal OPT's (Belady) with the same k. 1–8 sets, k = 1–8, n = 1–64, up to 2,048 requests. |

## Findings

See [REPORT.md](REPORT.md) for campaign results, findings (reported, not
fixed), harness validation and limitations. Minimized reproducers are in
`findings/`.

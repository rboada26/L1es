# L1es Fuzzing Report: AFL++ (afl.rs)

**Project:** Verified Cache Simulator (Benjamin Flin, Robert Boada). This covers the AFL++ part of the tool comparison in the proposal.
**Date:** 2026-11-26, updated 2026-12-07 (1-hour campaigns, `competitive` harness) and 2026-12-11 (MRU harnesses, §3.2)
**Code under test:** commit `a2d629e` (memory-backed cache simulator). The only addition is a library target (`src/lib.rs`, plus the matching `Cargo.toml`/`main.rs` changes) so harnesses can call the simulator; no simulator logic was changed. **No bugs were fixed. Findings are reported only.** Round 3 (§3.2) runs on commit `c1433f7` and later: the teammate's Verus-annotated simulator plus the new MRU policy.

## 1. Summary

| | |
|---|---|
| Harnesses | 7 (`smoke`, `transparency`, `lru`, `fifo`, `competitive`, `mru`, `mru_scan`) |
| Total executions | 173 M: 32.5 M in 5-minute campaigns (§3) + 94.5 M in 1-hour campaigns (§3.1) + 45.9 M in 1-hour MRU campaigns (§3.2) |
| Crashes saved | 784 from two root causes: 221 × F1 (`transparency`), 563 × F2 (`fifo`) |
| Hangs | 0 |
| Transparency violations | **0**: every execution that did not hit F1 satisfied the transparency property |
| LRU violations | **0**: every hit/miss outcome and every eviction matched the reference LRU model |
| FIFO violations | **F2**: after a flush, FIFO can evict the *newest* line instead of the oldest |
| MRU violations | **0**: every MRU eviction matched the reference model (18.5 M executions), and on looping scans MRU's misses always equalled OPT's (15.2 M executions) |
| Competitiveness violations | **0**: in 32.6 M executions, LRU and FIFO with 2h ways never missed more than 2h/(h+1) · OPT_h + h times |

**F1:** `Cache::preload` and `Memory::load` panic with an arithmetic overflow when a preload runs past address `u64::MAX` (debug builds). Severity: low. This is a robustness bug, not a transparency violation.

**F2:** FIFO replacement evicts the wrong line once a flush has emptied a way and the slot has been refilled. Severity: medium. Data stays correct, but the eviction order, and therefore hit/miss timing, is wrong.

## 2. Setup

| Item | Value |
|---|---|
| Fuzzer | AFL++ 4.33c through afl.rs (`cargo-afl` / `afl` 0.15.20) |
| Toolchain | rustc 1.87.0, debug profile (overflow checks and debug assertions on) |
| Instrumentation | afl.rs LLVM sanitizer coverage, persistent mode |
| Machine | Ubuntu, Linux 6.8, 20 cores |
| Campaigns | Round 1: 5 min wall-clock each: 4 instances on `transparency`, `lru` and `fifo`, 2 on `smoke` (one `-M` main plus `-S` secondaries each). Round 2: the same layout for 1 hour each, plus 4 instances on `competitive` for 1 hour. |
| System config | `kernel.core_pattern=core` (needed; see §6) |

### Harnesses

**`smoke`**: random sequences of read, write, flush and access on a fixed 4-set, 2-way, 16-byte-line cache, using 16-bit addresses. It has no oracle: it fails only on a panic. Its purpose is to validate the toolchain.

**`transparency`**: checks the proposal's *Transparency* property: the cache is invisible; it may change timing but never data.

- **Configuration space** (decoded from the input): direct-mapped, set-associative and fully associative caches; 1–8 sets, 1–4 ways, 1–64-byte lines; LRU, FIFO and Random replacement.
- **Operations:** read, write, flush, access, peek and preload. Addresses are a 64-bit base plus a 16-bit offset, so the whole address space is reachable, including the very top.
- **Oracle:** a flat reference memory (address → byte, where unwritten bytes read as 0).
  1. Every `read` and `peek` through the cache returns the reference value.
  2. After every touched address is flushed, main memory alone equals the reference, so no write-back was lost or stale.

The input format is documented at the top of `fuzz_targets/transparency.rs`.

**`lru`**: checks the proposal's *LRU correctness* property: the cache always evicts the least recently used line.

- **Configuration space:** LRU caches only. Direct-mapped, set-associative and fully associative; 1–8 sets, 1–8 ways (including non-powers of two), 1–64-byte lines.
- **Operations:** read, write, access, flush, peek and 1-byte preload. Preloads are kept to 1 byte so that F1 cannot mask LRU behaviour.
- **Oracle:** for each set, a reference list of tags ordered from least to most recently used.
  - A hit moves the tag to the most-recent end.
  - A miss appends the tag, first evicting the least recent tag if the set is full.
  - A flush removes the tag.
  - Peek and preload change nothing; they must not disturb replacement state.
- **Address mapping:** set index and tag are computed arithmetically (`line = addr / line_size`, `set = line % sets`, `tag = line / sets`), independently of the cache's own bit-slicing.
- **Checks:**
  1. Each read, write and access hits exactly when the model says the line is resident.
  2. After every operation, the affected set holds exactly the model's lines, so each eviction chose the LRU line.
  3. At the end, every set matches the model.

**`fifo`**: the same harness as `lru`, with the reference model changed to *first in, first out*. It checks FIFO caches only.

- **Oracle:** for each set, a queue of tags in load order, oldest first.
  - A hit changes nothing; unlike LRU, using a line doesn't affect FIFO order.
  - A miss appends the tag, first evicting the oldest tag if the set is full.
  - A flush removes the tag.
  - Peek and preload change nothing.
- **Seeds:** the campaign started from five seeds that do not reach the failing case (plain rotation, hits, peek/preload, several sets, direct-mapped), and all five pass. A hand-written seed that does trigger F2 (`findings/F2-handwritten-flush-middle.bin`) was set aside before fuzzing, so the fuzzer had to find F2 on its own.

**`competitive`**: checks the *competitiveness with OPT* properties: LRU is 2-competitive with the optimal offline policy given twice the cache, and FIFO's worst case matches LRU's.

- **Theorem checked** (Sleator & Tarjan 1985): an LRU or FIFO cache with k lines misses at most k/(k − h + 1) · OPT_h + h times on any request sequence, where OPT_h is the number of misses of Belady's optimal policy (evict the line whose next use is farthest in the future) with h lines. With k = 2h the bound is 2h/(h + 1) · OPT_h + h, which is below 2 · OPT_h + h.
- **Per set:** each set is an independent paging problem, so the simulator's set with k = 2h ways is compared with an OPT model of that set with h ways, computed in the harness.
- **Configuration space:** LRU and FIFO; set-associative (1–8 sets) and fully associative; h = 1–4 (k = 2–8 ways); 4-byte lines.
- **Operations:** reads and writes only, over 1–64 distinct lines, up to 1,024 requests. Flushes are excluded because the theorem is about demand paging, which has no flush; this also keeps F2 out.
- **Check:** at the end, for every set, `(h + 1) · misses ≤ 2h · OPT_h + h · (h + 1)` (the bound in integers).

**`mru`**: the same harness as `lru` for MRU caches. The reference list evicts the *most* recently used tag (the newest end) instead of the least.

**`mru_scan`**: checks that MRU is optimal on looping scans (`mru_is_opt_on_loop` and `mru_is_opt_on_file_scan` in `src/paging.rs`, both currently `admit()`ted, i.e. assumed rather than proven).

- **Requests:** a loop over n distinct lines repeated until `len` requests. By default the loop is a file of contiguous lines 0, 1, …, n − 1; the input can also give any order of up to 64 distinct line numbers.
- **Configuration space:** MRU only; set-associative (1–8 sets) and fully associative; k = 1–8 ways; 1–64-byte lines; n = 1–64; up to 2,048 requests mixing read, write and access.
- **Per set:** the requests that land in one set of a looping scan are themselves a looping scan, so each set is checked on its own.
- **Check:** for every set, the simulator's MRU misses **equal** OPT's (Belady, computed in the harness) with the same k. This is exact equality, not a bound.

## 3. Campaign results

Round 1 (5 minutes per campaign):

| Harness | Instance | Execs | Execs/s | Corpus | Stability | Edges | Crashes | Hangs |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| transparency | main | 1,991,719 | 6,615 | 414 | 94.15% | 838 / 3098 | 22 | 0 |
| transparency | s1 | 1,980,942 | 6,596 | 441 | 94.15% | 838 / 3098 | 17 | 0 |
| transparency | s2 | 2,953,370 | 9,836 | 429 | 94.15% | 838 / 3098 | 20 | 0 |
| transparency | s3 | 1,223,102 | 4,059 | 429 | 94.15% | 838 / 3098 | 7 | 0 |
| lru | main | 2,727,171 | 9,055 | 362 | 94.05% | 824 / 3528 | 0 | 0 |
| lru | s1 | 2,213,542 | 7,371 | 355 | 94.42% | 824 / 3528 | 0 | 0 |
| lru | s2 | 2,600,762 | 8,659 | 356 | 94.54% | 824 / 3528 | 0 | 0 |
| lru | s3 | 2,464,914 | 8,207 | 300 | 94.42% | 824 / 3528 | 0 | 0 |
| fifo | main | 2,379,656 | 7,907 | 430 | 94.24% | 833 / 3525 | 58 | 0 |
| fifo | s1 | 2,402,236 | 7,996 | 441 | 94.48% | 833 / 3525 | 64 | 0 |
| fifo | s2 | 2,018,823 | 6,724 | 385 | 94.12% | 833 / 3525 | 62 | 0 |
| fifo | s3 | 2,344,763 | 7,806 | 443 | 94.24% | 833 / 3525 | 64 | 0 |
| smoke | main | 3,072,772 | 10,229 | 124 | 91.82% | 379 / 2582 | 0 | 0 |
| smoke | s1 | 2,082,584 | 6,937 | 131 | 91.82% | 379 / 2582 | 0 | 0 |

The edge totals count every instrumented edge in the binary, including the attack modules and std code that these harnesses never call. The coverage percentage therefore understates coverage of the cache and memory code.

**Triage:** all 66 `transparency` crashes were replayed and grouped by panic site and message. All 66 have the same cause: `src/memory.rs:63:21: attempt to add with overflow`. All 248 `fifo` crashes fail the same check ("wrong line evicted") across sets 0–6, and in every one of them a line in the failing set was flushed before the bad eviction. That makes them one root cause (F2). The first appeared 0.3 s into the campaign. The `lru` and `smoke` campaigns saved no crashes.

### 3.1 One-hour campaigns

The same harnesses and seeds were rerun for 1 hour each, from scratch (separate output directory), on the same unmodified code. `competitive` was added in this round.

| Harness | Instances | Execs | Edges (main) | Stability | Crashes | Hangs |
|---|---:|---:|---:|---:|---:|---:|
| transparency | 4 | 9,316,621 | 839 / 3098 | 93.92% | 74 (all F1) | 0 |
| lru | 4 | 12,549,474 | 824 / 3528 | 94.05% | 0 | 0 |
| fifo | 4 | 22,467,453 | 833 / 3525 | 94.24% | 315 (all F2) | 0 |
| smoke | 2 | 17,555,473 | 379 / 2582 | 91.56% | 0 | 0 |
| competitive | 4 | 32,606,328 | 619 / 3132 | 91.60% | 0 | 0 |

**Triage:** all 74 `transparency` crashes panic at `src/memory.rs:63` (F1). All 315 `fifo` crashes fail "wrong line evicted", and every one of those inputs contains a flush (F2). No new root causes.

**Observations:**
- **Coverage plateaued within 5 minutes.** Edge counts after 1 hour match round 1 almost exactly (transparency 838 → 839; lru, fifo and smoke unchanged). The extra hour exercised the same code with more and longer operation sequences rather than reaching new code.
- **Throughput per core was lower** (about 600–2,600 execs/s against 4,000–10,000 in round 1). Inputs grow longer as the corpus evolves, and 18 instances plus unrelated builds shared 20 cores. Total executions were still about 3× round 1.

### 3.2 MRU campaigns (round 3)

Code under test: the teammate's Verus-annotated simulator merged into this branch, plus the MRU policy (`c1433f7`). `transparency` now also picks MRU, so it was rerun. 1 hour each, 4 instances each.

| Harness | Execs | Edges (main) | Stability | Crashes | Hangs |
|---|---:|---:|---:|---:|---:|
| mru | 18,461,183 | 839 / 3561 | 94.16% | 0 | 0 |
| mru_scan | 15,231,120 | 722 / 3256 | 92.24% | 0 | 0 |
| transparency | 12,256,791 | 849 / 3128 | 93.99% | 81 (all F1) | 0 |

**Triage:** all 81 `transparency` crashes panic in `Memory::load`, now at `src/memory.rs:261` after the Verus changes. This is still F1. The teammate's Verus contract for `Memory::load` now *requires* `addr + bytes.len() <= u64::MAX`, so the verified code rejects the overflowing case by precondition; the unchecked call from `Cache::preload` still panics in debug builds.

**No MRU violations, no MRU transparency violations,** and MRU equalled OPT on every looping scan tried.

## 4. Findings

### F1: Address overflow in `preload` / `Memory::load`

| | |
|---|---|
| Severity | Low (robustness; no data corruption) |
| Found by | `transparency`; 66 of 66 crashes |
| Sites | `src/memory.rs:63` (`Memory::load`) and `src/cache.rs:164` (`Cache::preload`) |
| Status | **Open, not fixed** |

**Description.** Both functions compute each byte's address as `addr + i as u64`. When a preload starts within `len - 1` bytes of `u64::MAX`, the addition overflows. In debug builds this panics.

**Call path:**
```
transparency::main::{{closure}}   fuzz_targets/transparency.rs:102
l1es::cache::Cache::preload        src/cache.rs:162
l1es::memory::Memory::load         src/memory.rs:63   <- panics
```

**Minimal reproducer.** `findings/F1-preload-overflow.bin` (21 bytes, minimized with `afl-tmin`):

```
00000000: 3030 3030 30ff ffff ffff ffff ff30 3030  00000........000
00000010: 3059 0000 17                             0Y...
```
Decoded:
- header: direct-mapped, 1 set, 64-byte lines, base address `0xffffffffffffffff`
- op 0: a read (not needed to trigger the bug; `afl-tmin` kept it)
- op 1 (`59 00 00 17`): preload 8 bytes at `0xffffffffffffffff`

Equivalent unit test:
```rust
let mut c = Cache::new(4, 2, 16);
c.preload(u64::MAX, &[1, 2, 3]);   // panics: attempt to add with overflow
```
Replay: `AFL_FUZZER_LOOPCOUNT=1 target/debug/transparency < findings/F1-preload-overflow.bin`

**Second, hidden site.** `Cache::preload` calls `Memory::load` first, so the fuzzer only ever saw the panic in `memory.rs`. In a throwaway copy with only the `memory.rs` site patched, the same input panics at `src/cache.rs:164`. Both sites need the same decision.

**Behaviour depends on the build profile.** Release builds have overflow checks off, so the addition wraps silently. In a release build, `preload(u64::MAX, &[1,2,3])` stores the bytes at `0xffffffffffffffff`, `0x0` and `0x1`, and reads return 1, 2, 3 (checked in the throwaway copy). The same call therefore panics in debug and succeeds in release.

**Impact.**
- Only `preload` (memory initialisation) is affected.
- `read`, `write`, `flush` and `access` never do address arithmetic past the line base, and the fuzzer found no failures in them.
- No wrong data is ever returned, so this is **not** a transparency violation.
- The CLI demos only preload at fixed low or kernel addresses (for example `0xffff_8880_0000_0000`), far from `u64::MAX`, so the CLI is unaffected.

**Open design question (for the team).** What should happen when a preload crosses the top of the address space?
- (a) Wrap at 2^64, like hardware address arithmetic. Use `wrapping_add` at both sites; the release behaviour already matches this.
- (b) Reject the call. Return an error, or panic with an explicit message in every build profile.

Either way, the debug and release builds should agree.

### F2: FIFO evicts the wrong line after a flush

| | |
|---|---|
| Severity | Medium (wrong replacement order; data stays correct) |
| Found by | `fifo`; 248 of 248 crashes, first after 0.3 s. It was also spotted earlier by code review. |
| Site | `src/set.rs:87–90` (`CacheSet::find_fifo_victim`), together with the "use an empty line first" step in `choose_victim` (`src/set.rs:59`) |
| Status | **Open, not fixed** |

**Description.**
- FIFO is implemented as a pointer (`fifo_index`) that rotates over *way numbers*, advancing by one each time a full set evicts.
- That gives the right order only while ways are filled strictly in rotation.
- A flush empties a way out of turn, and the next miss refills it immediately through the "empty line first" step, without moving the pointer.
- The pointer no longer matches load order: it can point at the line just loaded, so FIFO evicts the *newest* line instead of the oldest.

**Minimal reproducer.** `findings/F2-fifo-after-flush.bin` (30 bytes, minimized with `afl-tmin`). Decoded: a set-associative FIFO cache with 1 set, 3 ways and 64-byte lines.

| Op | Action | FIFO order after (oldest first) | Cache |
|---|---|---|---|
| 0–2 | read A, B, C | A B C | ways 0, 1, 2 = A, B, C; pointer → way 0 |
| 3 | flush A | B C | way 0 empty; pointer still → way 0 |
| 4 | read D | B C D | D fills empty way 0 |
| 5 | read A (miss, set full) | expected: evict **B** → C D A | **evicts way 0 = D (newest)** → B C A |

Harness output:
```
op 5: ... wrong line evicted; FIFO order before (oldest first): [B, C, D], expected victim: B
```
Replay: `AFL_FUZZER_LOOPCOUNT=1 target/debug/fifo < findings/F2-fifo-after-flush.bin`

**Impact.**
- No wrong *data*: the transparency harness covers FIFO configurations and found no violation. The error is in *which* line is evicted.
- Hit/miss outcomes and cycle counts for FIFO caches are wrong after a flush, which matters for a simulator meant for studying replacement policies and timing side channels.
- The current CLI doesn't trigger it. Every attack demo uses `Cache::new`, which is always LRU, and the FIFO configurations in `compare` never flush.
- It would affect any FIFO experiment involving flushes, such as Flush+Reload or Prime+Probe under FIFO.

**Note for the team.** A correct FIFO needs to record load order, for example a per-line load timestamp evicted oldest-first, rather than relying on way position. This is left as a design decision; nothing has been changed.

## 5. Harness validation (mutation testing)

A clean run only means something if the harness can detect violations. Three realistic transparency bugs were planted in `src/cache.rs`, one at a time. Each was fuzzed from the seed corpus, and `cache.rs` was restored afterwards (checksum verified).

| Mutant | Detected | Time to first crash | Failing check |
|---|---|---|---|
| M1: dirty line not written back on eviction | yes | < 1 s | memory matches the reference after flushing everything |
| M2: `flush` discards dirty data | yes | < 1 s | memory matches the reference after flushing everything |
| M3: `preload` leaves a stale cached copy | yes | < 1 s | memory matches the reference after flushing everything |

*Caveat:* these runs used a build in which F1 had been worked around and `Memory` used a deterministic map. That kept F1 from masking the mutants. Neither change affects what the harness checks.

**`lru` harness.** Four bugs were planted in `src/set.rs`, one at a time, in a throwaway copy of the crate. The real source was never modified. Each was fuzzed from the seed corpus for up to 120 s.

| Mutant | Detected | Time to first crash | Failing check |
|---|---|---|---|
| L1: evicts the *most* recently used line (`<` changed to `>`) | yes | < 1 s | wrong line evicted |
| L2: a hit does not refresh recency | yes | < 1 s | wrong line evicted |
| L3: victim selection skips the "use an empty line first" step | no (equivalent) | none in 120 s | none |
| L4: always evicts the last way | yes | < 1 s | wrong line evicted |

L3 is an *equivalent mutant*: no test could tell it apart from the original. Empty lines always have `last_access == 0` (`CacheLine::new` and `invalidate` both set it), while filled lines have timestamps of at least 1, because the global timestamp is incremented before every fill. The LRU search therefore already picks an empty line first, and removing the explicit step changes no behaviour.

**`competitive` harness.** Three bugs were planted in `src/set.rs`, one at a time, in a throwaway copy of the crate. Each was fuzzed from the seed corpus for 120 s on one core.

| Mutant | Detected | Time to first crash | Failing check |
|---|---|---|---|
| C1: LRU evicts the *most* recently used line | yes | 8 s | LRU with 8 ways missed 70 times; OPT with 4 ways missed 34; bound 58.4 |
| C2: FIFO pointer never advances (always evicts way 0) | yes | 14 s | FIFO with 8 ways missed 63 times; OPT with 4 ways missed 34; bound 58.4 |
| C3: a hit does not refresh recency | no (expected) | none in 120 s | none |

C3 survives by design: an LRU whose hits don't refresh recency behaves like FIFO, and FIFO satisfies the same competitive bound, so this property cannot tell the two apart. The `lru` harness catches the same bug as L2 in under a second. Each harness checks a different property, so they cover each other's blind spots.

**MRU harnesses.** Three bugs were planted in the MRU code in `src/set.rs`, one at a time, in a throwaway copy. Each was fuzzed for 120 s with each harness.

| Mutant | `mru` | `mru_scan` |
|---|---|---|
| R1: MRU evicts the *least* recently used line (`>` changed to `<`) | caught in 1.7 s | caught in 0.04 s (60 misses vs OPT's 46) |
| R2: victim selection skips the "use an empty line first" step | caught in 0.02 s | caught before fuzzing began: all 5 seeds fail, so AFL++ refuses to start |
| R3: a hit does not refresh recency | caught in 0.05 s | caught in 0.08 s (47 misses vs OPT's 46) |

R2 is not equivalent for MRU, unlike L3 for LRU. Empty lines have `last_access == 0`, which LRU would pick anyway, but MRU never picks them, so without the explicit step an MRU set only ever uses one way. R3 shows the value of an exact check: it costs only one extra miss on a looping scan and is still caught.

## 6. Other observations (not bugs)

1. **Nondeterminism lowers stability (91.8–94.2%).**
   - Cause: `Memory` stores lines in a `std::collections::HashMap`, which is seeded randomly on each run, so identical inputs take slightly different code paths.
   - Evidence: in an experimental build using `BTreeMap`, stability rose to 99.8%.
   - Effect: this doesn't affect correctness, but it makes AFL++'s coverage feedback noisier.
   - For the team: consider a deterministic map, or a fixed-seed hasher, for fuzzing builds.
2. **Ubuntu crash reporting hides crashes.** With the default `core_pattern`, which pipes core dumps to apport, AFL++ files every crash as a *timeout*. A planted panic went unreported as a crash until `core_pattern` was set to `core`.
3. **Persistent-mode replay.** afl.rs harness binaries stop themselves (`SIGSTOP`) after one input when run outside AFL++. Set `AFL_FUZZER_LOOPCOUNT=1` to replay a single input.
4. **Toolchain pinning.** The latest `cargo-afl` needs Rust 1.88. On Rust 1.87, `cargo-afl` 0.15.20 was used; the `afl` crate version in `fuzz/Cargo.toml` must match it.

## 7. Limitations

- **Fuzzing gives evidence, not proof.** 29.7 M (transparency), 22.6 M (LRU), 32.6 M (competitiveness), 18.5 M (MRU) and 15.2 M (MRU on looping scans) executions found no violation, but that doesn't rule one out.
- **The FIFO harness had no separate mutation testing.** It is the mutation-tested LRU harness with only the reference model changed. Its seeds without flushes all pass, and it found a real bug, so it neither falsely alarms on correct FIFO behaviour nor misses this incorrect one. Kani or Prusti could give bounded or full guarantees for the same property.
- **Bounded configurations:** at most 8 sets, 4 ways and 64-byte lines. Larger caches use the same code paths, but they weren't exercised.
- **Address locality:** each input's addresses fall within a 64 KiB window above a single base address. This window is what makes conflicts frequent; widely separated address pairs within one input were not explored.
- **Campaign length:** 5 minutes, then 1 hour, per harness. Coverage plateaued within the first 5 minutes. A release-profile build is future work.
- **Random replacement is not checked against a model** (LRU and FIFO are). Its victim is `access_count % ways`, which has no simple reference behaviour to compare against.
- **The competitive check uses the theorem's bound, including its additive `+ h`.** It catches policies that are far from optimal, but not small deviations that stay within the bound; exact LRU and FIFO behaviour is checked by `lru` and `fifo`.
- **MRU optimality is tested only on looping scans,** the case the theorem covers; on other request patterns MRU is not expected to be optimal.
- **Not yet covered:** timing bounds. Prime+Probe defenses were dropped from the project.

## 8. Reproducing

```bash
echo core | sudo tee /proc/sys/kernel/core_pattern   # once per boot
cd L1es/fuzz
cargo afl build
mkdir -p out
AFL_SKIP_CPUFREQ=1 cargo afl fuzz -V 300 -M main -i seeds/transparency -o out/transparency target/debug/transparency
AFL_SKIP_CPUFREQ=1 cargo afl fuzz -V 300 -S s1   -i seeds/transparency -o out/transparency target/debug/transparency
# ...more -S instances as cores allow
```

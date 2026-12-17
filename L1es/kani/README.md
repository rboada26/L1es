# Kani checks: setup, how to run, results

The harnesses are in `mod kani_checks` at the end of [`../src/cache.rs`](../src/cache.rs). They
check, for every sequence of operations up to a bound, that:

- **Transparency** (`transparency_*`): every read returns what a flat reference memory holds,
  across any 4 reads, writes and flushes at any of 16 addresses.
- **Preload** (`preload_*`): the same, for a read after 3 such operations and then a preload of
  0–4 bytes at any address.
- **LRU competitiveness** (`lru_competitive_h1`, `_h2`): LRU with 2h lines misses at most twice
  as often as any h-line policy, over 8 requests.

Each checked property sits next to a `kani::cover!`. If no execution reaches the property, the
cover comes back UNSATISFIABLE, so a vacuous "pass" shows up.

The cache is 8 bytes with 2-byte lines (4 sets × 1 way, 2 × 2, or 1 × 4) over 16 bytes of
memory, so lines get evicted.

## Results

Measured on an Apple M2 with 16 GB, using Kani 0.68.0, patched CBMC 6.11.0 (see below), Bitwuzla
0.11.0 and `run_harness.sh`. All runs had every check in `src/` selected, and the cover was
satisfied in each pass.

| Harness | Result | Time | Peak solver memory |
|---|---|---|---|
| `transparency_direct_mapped` | pass | 2 h 34 m | 3.9 GB |
| `transparency_2way_lru` | pass | 2 h 14 m | 4.6 GB |
| `transparency_2way_fifo` | pass | 5 h 44 m | 5.7 GB |
| `transparency_2way_random` | pass | 6 h 48 m | 5.1 GB |
| `transparency_fully_associative` | pass | 36 m | 3.5 GB |
| `preload_direct_mapped` | pass | 3 h 54 m | 6.7 GB |
| `preload_2way_lru` | pass | 19 h 38 m | 4.2 GB |
| `preload_2way_fifo`, `_2way_random`, `_fully_associative` | not finished | stopped after 5–25 h | |
| `lru_competitive_h1`, `_h2` | not run with the patched CBMC | | |

Limits of these results:

- **4 operations** is enough to fill a set, evict a dirty line and read it back in the
  direct-mapped and 2-way caches. The 4-way fully associative cache would need 6, which is out of
  reach: each extra operation costs roughly 5× in time.
- **The checks cover the crate's own code**: its assertions, overflow, division and
  `unreachable!` checks, and index bounds. Kani's checks inside the standard library and its
  memory-safety checks are switched off (`--no-memory-safety-checks` and related flags). Safe
  Rust already guarantees memory safety, and those checks would dominate the problem.
- **These runs used the code from before two later changes.**
  - The merge of `check_transparency` and `read_write_flush` (commit "Merge check_transparency
    and read_write_flush") keeps the same operations and properties. It adds a cover to the
    read after a preload.
  - The MRU replacement policy isn't used by these harnesses, but its victim search adds 2
    checks: an `unreachable!` and a loop bound. `transparency_direct_mapped` has 74 checks now,
    72 in the measured runs.
  - On the current code, the 1-operation version of that harness passes in 70 s.

## Setup

1. **Kani 0.68.0**

   ```bash
   cargo install --locked kani-verifier --version 0.68.0
   cargo kani setup
   ```

2. **Bitwuzla** on your `PATH`, for example `brew install bitwuzla` (0.11.0 was used).

3. **Patch Kani's CBMC.** Without this patch, Bitwuzla results are wrong, not just slow.
   CBMC 6.11.0, bundled with Kani 0.68.0, writes the `(result, overflow)` pair of Rust's
   `overflowing_*` operations in one order and reads it back in the other in the SMT2 output it
   sends to Bitwuzla. This is [diffblue/cbmc#9215](https://github.com/diffblue/cbmc/issues/9215).
   In this crate it made a pointer-offset check fail on every path, and Kani then assumed it,
   so every path past the first cache lookup was silently pruned and everything "passed". The
   default SAT solver (CaDiCaL) doesn't use that code path and is unaffected.

   [`cbmc-6.11.0-issue9215.patch`](cbmc-6.11.0-issue9215.patch) fixes it. It changes
   `src/solvers/smt2/smt2_conv.cpp` only. To build it, you need CMake, a C++ compiler, flex and
   bison:

   ```bash
   git clone --depth 1 --branch cbmc-6.11.0 https://github.com/diffblue/cbmc.git
   cd cbmc
   git apply /path/to/L1es/L1es/kani/cbmc-6.11.0-issue9215.patch
   cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DWITH_JBMC=OFF
   cmake --build build --target cbmc -j8
   cp ~/.kani/kani-0.68.0/bin/cbmc ~/.kani/kani-0.68.0/bin/cbmc.orig   # keep the original
   cp build/bin/cbmc ~/.kani/kani-0.68.0/bin/cbmc
   ~/.kani/kani-0.68.0/bin/cbmc --version    # should end in "-dirty"
   ```

   Reinstalling or upgrading Kani puts the unpatched CBMC back.

## Running

```bash
cd L1es                                         # the crate
kani/run_harness.sh transparency_direct_mapped  # one harness; repeat for the others
```

The script prints a summary when it finishes. Logs are in `target/kani-runs/HARNESS-bitwuzla/`:
`summary.txt` and `cbmc.log`. A pass looks like this:

```
 ** 0 of 74 failed
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
```

The number of checks depends on the harness (74 for `transparency_direct_mapped`).

Expect hours per harness; see the table above. Run harnesses one at a time.

**What the script adds to a plain `cargo kani --harness ...`:**
- Gives every loop its exact bound with `--unwindset`, computed by `make_unwindset.py` from the
  harness's cache shape and operation count.
- Selects the crate's own checks and covers with `--property`.
- Passes `--no-array-field-sensitivity` to CBMC.
- Watches memory. It stops the run if the solver goes over 8 GB, or if the machine's free memory
  falls below 25%. You can change these with `MAX_SOLVER_GB` and `MIN_FREE_PCT`. The free-memory
  check covers the whole machine, so other memory-heavy programs can stop a healthy run.

A plain `cargo kani --harness transparency_direct_mapped` also works. It checks everything,
including standard-library and memory-safety checks, with a blanket unwind bound of 9, and it
uses the default SAT solver (CaDiCaL). We haven't measured it at 4 operations.

## Why the Kani build of the cache looks different

Kani turns each harness into one formula for the solver. The size of that formula decided what
was feasible:

- **`Memory`'s `HashMap` is replaced** under `#[cfg(kani)]` by `FlatMap` (in `src/memory.rs`),
  an array indexed by address. Hashing would otherwise be modelled bit by bit.
- **A line's bytes are a fixed-size array** (`src/fixed_vec.rs`), not a heap `Vec`. Kani models
  each heap allocation on each path as a separate unknown byte array. The cache allocates on
  every miss and write-back, so that blew up.
- **Sets and ways stay heap `Vec`s.** Making them fixed-size too puts the whole cache in one
  object. With Bitwuzla, CBMC's SMT2 conversion then never finished, even for 1 operation. With
  CaDiCaL it worked, but used about twice the memory (2 operations: 397 s, 8.6 GB).
- **Splitting the address into 16 concrete cases** (a `match` with one arm per address) made
  things worse with this layout: 7× more variables and 3.4× slower at 1 operation. That split
  only pays off when everything is fixed-size, because then a single symbolic index makes CBMC
  encode a selection over the whole cache.

These replacements apply only under `cfg(kani)`. Normal builds, tests and Verus see the
original code.

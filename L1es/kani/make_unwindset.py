"""Build a CBMC --unwindset string giving each loop in a Kani harness its real bound.

Usage: python3 make_unwindset.py LOOPS_TXT WAYS SETS OPS
  LOOPS_TXT  `goto-instrument --show-loops` output for the harness's linked goto program
  WAYS SETS  the harness's cache shape (e.g. 2 2 for the 2-way caches)
  OPS        the harness's operation count; for a preload harness, its setup count;
             for a paging harness, its request count

A loop that runs k times needs bound k+1 (the extra unwinding checks that it really exits).
Too low a bound is not unsound: CBMC's unwinding assertion fails and says so. Loops that
match no rule keep the harness's #[kani::unwind] bound; they are listed on stderr.
"""
import re, sys

loops_txt, ways, sets = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
OPS = int(sys.argv[4])
LINE, MAX_PRELOAD = 2, 4   # bytes per line and longest preload in kani_checks

# (pattern that must appear in the loop's "file ... function ..." line, bound)
RULES = [
    # The cache's own loops (keyed by function, so edits elsewhere in a file don't break them).
    (r"function cache::Cache::from_config$", sets + 1),            # build sets
    (r"function set::CacheSet::new$", ways + 1),                   # build ways
    (r"function set::CacheSet::find_lru_victim$", ways + 1),
    (r"function set::CacheSet::find_mru_victim$", ways + 1),
    (r"<std::slice::Iter<'_, line::CacheLine> as std::iter::Iterator>::position", ways + 1),  # find / choose_victim
    (r"function memory::Memory::load$", MAX_PRELOAD + 1),
    (r"function cache::Cache::preload$", MAX_PRELOAD + 1),
    # Dropping the sets' and ways' Vecs.
    (r"drop_glue::<\[set::CacheSet\]>", sets + 1),
    (r"drop_glue::<\[line::CacheLine\]>", ways + 1),
    # Kani-only FixedVec (fixed_vec.rs) for line bytes: fills its whole array.
    (r"try_from_fn_erased::<std::ops::try_trait::NeverShortCircuit<u8>", LINE + 1),
    # Kani's library: `do { } while (0)` inside its assert macro.
    (r"function __rust_(dealloc|alloc|alloc_zeroed|realloc)$", 2),
    # Harnesses (kani_checks in cache.rs).
    (r"function cache::kani_checks::check_transparency$", OPS + 1),  # operations / preload setup
    (r"function cache::kani_checks::preload$", MAX_PRELOAD + 1),     # copy into `ideal`
    (r"function cache::kani_checks::check_lru_competitive::<\d+>$", OPS + 1),  # paging requests
]

cur, out = None, []
for line in open(loops_txt):
    m = re.match(r"Loop (\S+):", line)
    if m:
        cur = m.group(1)
        continue
    if cur and line.strip().startswith("file"):
        for pat, bound in RULES:
            if re.search(pat, line.rstrip()):
                out.append(f"{cur}:{bound}")
                break
        else:
            print(f"unmatched (left at the harness's unwind bound): {line.strip()[:140]}", file=sys.stderr)
        cur = None
print(",".join(out))

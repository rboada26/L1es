#!/bin/bash
# Run one Kani harness the way the reported results were produced (see kani/README.md).
#
# Usage: kani/run_harness.sh HARNESS [SOLVER] [TIMEOUT]
#   HARNESS  a harness in `mod kani_checks` (src/cache.rs), e.g. transparency_2way_lru
#   SOLVER   any `cargo kani --solver` value; default bitwuzla (needs the patched CBMC)
#   TIMEOUT  e.g. 30m; default none
# Run from anywhere; results go to target/kani-runs/HARNESS-SOLVER/ (summary.txt, cbmc.log).
#
# What it does differently from a plain `cargo kani --harness HARNESS`:
#  - Gives every loop its real bound with --unwindset (make_unwindset.py), instead of the
#    harness's blanket #[kani::unwind].
#  - Checks only the crate's own properties: the harness's asserts and covers, and every
#    panic/overflow/bounds check in src/ (PROPSET=crate). The paging harnesses use
#    PROPSET=paging. Kani's standard-library and memory-safety checks are left out.
#  - Passes --no-array-field-sensitivity to CBMC (CBMC_EXTRA; set CBMC_EXTRA= to drop it).
#  - Watches memory and stops the run if the solver passes MAX_SOLVER_GB (default 8) or the
#    machine's free memory falls under MIN_FREE_PCT (default 25).
set -u
H=$1; SOLVER=${2:-bitwuzla}; TIMEOUT=${3:-}
HERE=$(cd "$(dirname "$0")" && pwd); CRATE=$(dirname "$HERE")
CBMC_EXTRA=${CBMC_EXTRA---no-array-field-sensitivity}
MIN_FREE_PCT=${MIN_FREE_PCT:-25}; MAX_SOLVER_KB=$(( ${MAX_SOLVER_GB:-8} * 1000000 ))
[ -f "$HOME/.cargo/env" ] && . "$HOME/.cargo/env"
KANI_BIN=${KANI_BIN:-$(ls -d "$HOME"/.kani/kani-*/bin 2>/dev/null | tail -1)}
export PATH=$KANI_BIN:$PATH
cd "$CRATE"

# The harness's cache shape and operation count, read from src/cache.rs so they stay in sync.
const() { grep -oE "const $1: usize = [0-9]+" src/cache.rs | grep -oE "[0-9]+$"; }
case $H in
  transparency_direct_mapped|preload_direct_mapped)         WAYS=1; SETS=4 ;;
  transparency_2way_*|preload_2way_*)                       WAYS=2; SETS=2 ;;
  transparency_fully_associative|preload_fully_associative) WAYS=4; SETS=1 ;;
  lru_competitive_h1)                                       WAYS=2; SETS=1 ;;
  lru_competitive_h2)                                       WAYS=4; SETS=1 ;;
  *) echo "unknown harness: $H"; exit 1 ;;
esac
case $H in
  transparency_*) OPS=$(const OPS);           PROPSET=${PROPSET:-crate} ;;
  preload_*)      OPS=$(const PRELOAD_SETUP); PROPSET=${PROPSET:-crate} ;;
  lru_*)          OPS=$(const REQUESTS);      PROPSET=${PROPSET:-paging} ;;
esac

OUT=$CRATE/target/kani-runs/$H-$SOLVER; mkdir -p "$OUT"; rm -f "$OUT"/*
KANI_FLAGS="--no-memory-safety-checks --no-overflow-checks --no-undefined-function-checks --no-assertion-reach-checks"
# Build and link the harness with the same flags as the real run. Kani can't parse CBMC's
# --show-properties output and exits with an error, but the linked program is left behind.
cargo kani $KANI_FLAGS --harness "cache::kani_checks::$H" --exact -Z unstable-options \
  --cbmc-args --show-properties > "$OUT/build.log" 2>&1
# [0-9] before the name is the end of its mangled length prefix, so a harness whose name ends
# in another's (e.g. x_transparency_2way_lru) can't be picked up by mistake.
F=$(ls -t target/kani/*/debug/build/L1es/*/out/*kani_checks*[0-9]$H.out 2>/dev/null | head -1)
[ -n "$F" ] || { echo "build failed, see $OUT/build.log"; exit 1; }
goto-instrument --show-loops "$F" > "$OUT/loops.txt" 2>/dev/null
python3 -I "$HERE/make_unwindset.py" "$OUT/loops.txt" $WAYS $SETS $OPS > "$OUT/unwindset.txt" 2> "$OUT/unmatched.txt"

# Choose the properties to check, by class and source location.
cbmc --object-bits 16 "$F" --show-properties --json-ui 2>/dev/null > "$OUT/properties.json"
PROPS=$(python3 -I -c '
import json,sys
props=[p for m in json.load(open(sys.argv[1])) for p in m.get("properties",[])]
def crate(p):   # panic/overflow/unreachable checks in the crate, and bounds checks for v[i]
    loc=p.get("sourceLocation",{}); f=loc.get("file","")
    # Kani tags inlined standard-library code with line 0 of the crate root (src/lib.rs): skip it.
    own=f.startswith("src/") and str(loc.get("line","0"))!="0" and p.get("class") in ("assertion","arithmetic_overflow","unreachable")
    vec_index="SliceIndex<" in p["name"] and p.get("class")=="assertion"
    return own or vec_index
def paging(p):  # the competitive-ratio asserts
    return p.get("class") in ("assertion","cover") and "LRU" in p.get("description","")
def own_cover(p):  # kani::cover! in the crate: shows the checks were reached (not vacuous)
    return p.get("class")=="cover" and p.get("sourceLocation",{}).get("file","").startswith("src/")
for p in props:
    if own_cover(p) or crate(p) or (sys.argv[2]=="paging" and paging(p)): print(p["name"])
' "$OUT/properties.json" $PROPSET)
NPROPS=$(echo "$PROPS" | grep -c .)
[ "$NPROPS" -ge 3 ] || { echo "too few properties: $PROPS" | tee "$OUT/summary.txt"; exit 1; }
echo "$PROPS" > "$OUT/selected_properties.txt"
PROP_ARGS=(); while read -r p; do PROP_ARGS+=(--property "$p"); done <<< "$PROPS"
echo "harness $H: $NPROPS properties ($PROPSET), ways=$WAYS sets=$SETS ops=$OPS solver=$SOLVER timeout=${TIMEOUT:-none} cbmc_extra='$CBMC_EXTRA'" > "$OUT/summary.txt"

# Memory guard. A runaway solver once made a 16 GB laptop unresponsive.
free_pct() {
  if command -v memory_pressure > /dev/null; then   # macOS
    memory_pressure 2>/dev/null | awk -F': ' '/free percentage/ {sub("%","",$2); print $2+0}'
  else                                               # Linux
    awk '/MemTotal/ {t=$2} /MemAvailable/ {a=$2} END {if (t) print int(a*100/t)}' /proc/meminfo
  fi
}
SOLVERS="cbmc|bitwuzla|z3|cvc5|kissat"
BEFORE=$(pgrep -x "$SOLVERS" | sort)
ours() { comm -13 <(echo "$BEFORE") <(pgrep -x "$SOLVERS" | sort); }   # started by this run
while [ "$(free_pct)" -lt 40 ]; do echo "$(date +%H:%M:%S) waiting: free $(free_pct)% < 40%" >> "$OUT/mem.log"; sleep 10; done
if [ "$(uname)" = Darwin ]; then TIME="/usr/bin/time -l"; else TIME="/usr/bin/time -v"; fi

$TIME cargo kani --solver $SOLVER $KANI_FLAGS --harness "cache::kani_checks::$H" --exact \
  -Z unstable-options ${TIMEOUT:+--harness-timeout $TIMEOUT} \
  --cbmc-args $CBMC_EXTRA --unwindset "$(cat "$OUT/unwindset.txt")" "${PROP_ARGS[@]}" \
  > "$OUT/cbmc.log" 2>&1 &
CP=$!
while kill -0 $CP 2>/dev/null; do
  sleep 5
  P=$(ours | tr '\n' ',' | sed 's/,$//')
  rss=0; [ -n "$P" ] && rss=$(ps -o rss= -p "$P" 2>/dev/null | awk '{s+=$1} END {print s+0}')
  free=$(free_pct)
  echo "$(date +%H:%M:%S) rss_kb=$rss free_pct=$free" >> "$OUT/mem.log"
  why=""
  [ "$rss" -gt $MAX_SOLVER_KB ] && why="solver memory ${rss} KB over ${MAX_SOLVER_KB} KB"
  [ -n "$free" ] && [ "$free" -lt $MIN_FREE_PCT ] && why="system free memory ${free}% under ${MIN_FREE_PCT}%"
  if [ -n "$why" ]; then
    kill $(ours) $CP 2>/dev/null
    echo "$(date +%H:%M:%S) killed: $why" | tee -a "$OUT/mem.log" >> "$OUT/summary.txt"
    break
  fi
done
wait $CP 2>/dev/null
# Kani's --harness-timeout stops CBMC but not the solver CBMC started. Stop any still running.
for p in $(ours); do kill $p && echo "stopped leftover solver $p" >> "$OUT/summary.txt"; done

grep -vE 'nwinding loop|aborting path' "$OUT/cbmc.log" | grep -E 'Runtime Symex|size of program|VCC|variables, |Runtime Solver|Runtime decision procedure|FAILURE|failed \(| of [0-9]+ failed|cover properties|VERIFICATION|Verification Time|timed out|real|aximum resident|rror' >> "$OUT/summary.txt"
grep -B2 -A3 'Status: SATISFIED\|Status: UNSATISFIABLE' "$OUT/cbmc.log" | grep -E 'Status|Description' | paste - - >> "$OUT/summary.txt"
awk '/rss_kb/ {split($2,a,"="); split($3,b,"="); if (a[2]>m) m=a[2]; if (min=="" || b[2]<min) min=b[2]} END {printf "peak solver memory: %.1f GB, lowest system free: %s%%\n", m/1048576, min}' "$OUT/mem.log" >> "$OUT/summary.txt"
cat "$OUT/summary.txt"

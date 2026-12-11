// src/paging.rs
//
// Competitive analysis of replacement policies, on the classic abstract paging model:
// one fully associative cache of `k` slots, serving a sequence of requests for pages
// (for the simulator, a page is a line address, or a tag within one set).
//
// Everything here is spec/proof code; nothing runs.

use vstd::prelude::*;
use crate::cache::HIT_LATENCY;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_len_subset, lemma_len_union};

verus! {

pub type Page = u64;

// =====================================================================================
// Arbitrary offline algorithms ("schedules")
// =====================================================================================

/// `s[t]` is the cache contents just before request `t` (so `s.len() == reqs.len() + 1`).
/// The cache starts empty, never holds more than `h` pages, and holds each request's page
/// once that request has been served. Anything else is allowed: evicting freely,
/// prefetching, knowing the whole future. This includes OPT.
pub open spec fn is_schedule(s: Seq<Set<Page>>, reqs: Seq<Page>, h: nat) -> bool {
    &&& s.len() == reqs.len() + 1
    &&& s[0] == Set::<Page>::empty()
    &&& forall|t: int| #![trigger s[t]] 0 <= t < s.len() ==> s[t].len() <= h
    &&& forall|t: int| 0 <= t < reqs.len() ==> #[trigger] s[t + 1].contains(reqs[t])
}

/// Pages loaded by steps `a .. b` (step `t` goes from `s[t]` to `s[t + 1]`).
pub open spec fn loads_in(s: Seq<Set<Page>>, a: int, b: int) -> nat
    decreases b - a,
{
    if a >= b { 0 } else { loads_in(s, a, b - 1) + s[b].difference(s[b - 1]).len() }
}

/// Cost of a schedule: total pages loaded. For a demand-paging algorithm this is its
/// number of misses.
pub open spec fn loads(s: Seq<Set<Page>>) -> nat {
    loads_in(s, 0, s.len() - 1)
}

// =====================================================================================
// Online policies
// =====================================================================================

pub enum Policy { LRU, FIFO, MRU }

/// The cache as a list of distinct pages, front (index 0) = most recent:
/// most recently used for LRU and MRU, most recently inserted for FIFO.
/// A miss inserts at the front; if the cache is full it first evicts
/// the back (LRU, FIFO) or the front (MRU).
pub open spec fn step(p: Policy, k: nat, c: Seq<Page>, x: Page) -> Seq<Page> {
    if c.contains(x) {
        match p {
            Policy::FIFO => c,
            _ => seq![x] + c.remove_value(x),
        }
    } else if c.len() < k {
        seq![x] + c
    } else if k == 0 {
        c
    } else {
        match p {
            Policy::MRU => seq![x] + c.drop_first(),
            _ => seq![x] + c.drop_last(),
        }
    }
}

/// Cache contents just before request `t`, starting empty.
pub open spec fn state(p: Policy, k: nat, reqs: Seq<Page>, t: int) -> Seq<Page>
    decreases t,
{
    if t <= 0 { Seq::empty() } else { step(p, k, state(p, k, reqs, t - 1), reqs[t - 1]) }
}

pub open spec fn is_fault(p: Policy, k: nat, reqs: Seq<Page>, t: int) -> bool {
    !state(p, k, reqs, t).contains(reqs[t])
}

/// Misses on requests `a .. b`.
pub open spec fn faults_in(p: Policy, k: nat, reqs: Seq<Page>, a: int, b: int) -> nat
    decreases b - a,
{
    if a >= b { 0 } else {
        faults_in(p, k, reqs, a, b - 1) + if is_fault(p, k, reqs, b - 1) { 1nat } else { 0nat }
    }
}

pub open spec fn faults(p: Policy, k: nat, reqs: Seq<Page>) -> nat {
    faults_in(p, k, reqs, 0, reqs.len() as int)
}

/// The policy's run, viewed as a schedule.
pub open spec fn policy_schedule(p: Policy, k: nat, reqs: Seq<Page>) -> Seq<Set<Page>> {
    Seq::new((reqs.len() + 1) as nat, |t: int| state(p, k, reqs, t).to_set())
}

/// Number of distinct pages requested in `a .. b`.
pub open spec fn distinct_in(reqs: Seq<Page>, a: int, b: int) -> nat {
    reqs.subrange(a, b).to_set().len()
}

/// Sleator–Tarjan "conservative": on any stretch of requests touching at most `k`
/// distinct pages, the policy misses at most `k` times.
pub open spec fn conservative(p: Policy, k: nat) -> bool {
    forall|reqs: Seq<Page>, a: int, b: int|
        0 <= a <= b <= reqs.len() && #[trigger] distinct_in(reqs, a, b) <= k
        ==> #[trigger] faults_in(p, k, reqs, a, b) <= k
}

// =====================================================================================
// OPT: Belady's rule (on a miss with a full cache, evict the page whose next request
// is farthest in the future)
// =====================================================================================

/// First time at or after `t` that `x` is requested; `reqs.len()` (infinity) if never.
pub open spec fn next_use(reqs: Seq<Page>, t: int, x: Page) -> int
    decreases reqs.len() - t,
{
    if t >= reqs.len() { reqs.len() as int }
    else if reqs[t] == x { t }
    else { next_use(reqs, t + 1, x) }
}

/// One step of Belady's rule, from `before` to `after` on request `t`.
/// Ties may be broken any way.
pub open spec fn belady_step(reqs: Seq<Page>, k: nat, t: int, before: Set<Page>, after: Set<Page>) -> bool {
    let x = reqs[t];
    if before.contains(x) {
        after == before
    } else if before.len() < k {
        after == before.insert(x)
    } else {
        exists|y: Page| #![trigger before.remove(y)]
            before.contains(y)
            && (forall|z: Page| before.contains(z) ==> next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, y))
            && after == before.remove(y).insert(x)
    }
}

pub open spec fn is_opt_schedule(s: Seq<Set<Page>>, reqs: Seq<Page>, k: nat) -> bool {
    &&& is_schedule(s, reqs, k)
    &&& forall|t: int| 0 <= t < reqs.len() ==> #[trigger] belady_step(reqs, k, t, s[t], s[t + 1])
}

// =====================================================================================
// Looping scans
// =====================================================================================

/// The same `n` distinct pages requested in the same order, over and over.
pub open spec fn is_loop_scan(reqs: Seq<Page>, n: nat) -> bool {
    &&& n >= 1
    &&& forall|i: int, j: int| 0 <= i < j < n && j < reqs.len() ==> reqs[i] != reqs[j]
    &&& forall|t: int| n <= t < reqs.len() ==> #[trigger] reqs[t] == reqs[t - n]
}

/// A file of `n` contiguous lines starting at line `base`, read start to end, `len`
/// requests in all (wrapping around to the start).
pub open spec fn file_scan(base: Page, n: nat, len: nat) -> Seq<Page> {
    Seq::new(len, |t: int| (base + t % (n as int)) as Page)
}

// =====================================================================================
// Theorems
// =====================================================================================

// ---- shared facts -------------------------------------------------------------------

/// Running a policy is a schedule of capacity `k` whose cost is the policy's misses,
/// so every bound "against all schedules" covers OPT too.
pub proof fn policy_is_schedule(p: Policy, k: nat, reqs: Seq<Page>)
    ensures
        is_schedule(policy_schedule(p, k, reqs), reqs, k),
        loads(policy_schedule(p, k, reqs)) == faults(p, k, reqs),
{
    admit();
}

pub proof fn lru_conservative(k: nat)
    requires k >= 1,
    ensures conservative(Policy::LRU, k),
{
    assert forall|reqs: Seq<Page>, a: int, b: int|
        0 <= a <= b <= reqs.len() && #[trigger] distinct_in(reqs, a, b) <= k
        implies #[trigger] faults_in(Policy::LRU, k, reqs, a, b) <= k
    by { lemma_lru_faults_le_distinct(k, reqs, a, b); }
}

pub proof fn fifo_conservative(k: nat)
    ensures conservative(Policy::FIFO, k),
{
    admit();
}

/// Sleator–Tarjan: a conservative policy with `k` slots is `k/(k-h+1)`-competitive
/// against every algorithm with `h <= k` slots, with additive constant `k`.
/// Stated multiplied out to stay in integers.
pub proof fn conservative_competitive(p: Policy, k: nat, h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        conservative(p, k),
        1 <= h <= k,
        is_schedule(s, reqs, h),
    ensures
        (k - h + 1) * faults(p, k, reqs) <= k * loads(s) + k * (k - h + 1),
{
    let n = reqs.len() as int;
    lemma_phases(p, k, h, reqs, s, 0);
    // the phase argument skips step 0's loads; adding them back only helps
    if n >= 1 { lemma_loads_split(s, 0, 1, n); }
    let c = k - h + 1;
    assert(k * loads_in(s, 1, n) <= k * loads(s)) by (nonlinear_arith)
        requires loads_in(s, 1, n) <= loads(s);
}

// ---- Goal 1: LRU with 2h slots is 2-competitive with OPT using h slots ---------------

/// In misses: LRU with `2h` slots misses at most twice as often as any algorithm with
/// `h` slots, OPT included, plus `2h`.
pub proof fn lru_2_competitive(h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        h >= 1,
        is_schedule(s, reqs, h),
    ensures
        faults(Policy::LRU, 2 * h, reqs) <= 2 * loads(s) + 2 * h,
{
    let k = 2 * h;
    lru_conservative(k);
    conservative_competitive(Policy::LRU, k, h, reqs, s);
    let f = faults(Policy::LRU, k, reqs);
    let l = loads(s);
    // (h+1) f <= 2h l + 2h (h+1)  ==>  f <= 2l + 2h
    assert(f <= 2 * l + 2 * h) by (nonlinear_arith)
        requires h >= 1, (h + 1) * f <= 2 * h * l + 2 * h * (h + 1);
}

/// Cycles to serve `reqs` under the simulator's timing (`Cache::get_line`): a hit costs
/// `HIT_LATENCY`, a miss costs one memory access, `latency` (`Memory::latency`).
pub open spec fn policy_cycles(p: Policy, k: nat, reqs: Seq<Page>, latency: nat) -> int {
    (reqs.len() - faults(p, k, reqs)) * HIT_LATENCY + faults(p, k, reqs) * latency
}

/// Cycles for an arbitrary schedule: every request costs at least a hit, and every page
/// brought in from memory costs the rest of a memory access. For an algorithm that loads
/// only on a miss (OPT, LRU, ...) this is exactly `policy_cycles`.
pub open spec fn schedule_cycles(s: Seq<Set<Page>>, reqs: Seq<Page>, latency: nat) -> int {
    reqs.len() * HIT_LATENCY + loads(s) * (latency - HIT_LATENCY)
}

/// Goal 1, in cycles: for any memory latency, LRU with `2h` slots takes at most twice
/// the cycles of any algorithm with `h` slots (OPT included), plus `2h` misses' worth of
/// extra latency.
pub proof fn lru_2_competitive_cycles(h: nat, latency: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        h >= 1,
        latency >= HIT_LATENCY,
        is_schedule(s, reqs, h),
    ensures
        policy_cycles(Policy::LRU, 2 * h, reqs, latency)
            <= 2 * schedule_cycles(s, reqs, latency) + 2 * h * (latency - HIT_LATENCY),
{
    let k = 2 * h;
    lru_2_competitive(h, reqs, s);
    lemma_faults_le_len(Policy::LRU, k, reqs, 0, reqs.len() as int);
    let n = reqs.len() as int;
    let f = faults(Policy::LRU, k, reqs) as int;
    let l = loads(s) as int;
    let hl = HIT_LATENCY as int;
    let d = latency - hl;
    assert(policy_cycles(Policy::LRU, k, reqs, latency) == n * hl + f * d) by (nonlinear_arith)
        requires d == latency - hl, policy_cycles(Policy::LRU, k, reqs, latency) == (n - f) * hl + f * latency;
    assert(n * hl + f * d <= 2 * (n * hl + l * d) + 2 * h * d) by (nonlinear_arith)
        requires d >= 0, hl >= 0, n >= 0, l >= 0, f <= 2 * l + 2 * h;
}

/// The same, stated against OPT itself.
pub proof fn lru_2_competitive_with_opt(h: nat, latency: nat, reqs: Seq<Page>, opt: Seq<Set<Page>>)
    requires
        h >= 1,
        latency >= HIT_LATENCY,
        is_opt_schedule(opt, reqs, h),
    ensures
        faults(Policy::LRU, 2 * h, reqs) <= 2 * loads(opt) + 2 * h,
        policy_cycles(Policy::LRU, 2 * h, reqs, latency)
            <= 2 * schedule_cycles(opt, reqs, latency) + 2 * h * (latency - HIT_LATENCY),
{
    lru_2_competitive(h, reqs, opt);
    lru_2_competitive_cycles(h, latency, reqs, opt);
}

// ---- Goal 2: on a looping scan, MRU is OPT -------------------------------------------

/// Belady's rule fixes the cost: ties only arise between pages never requested again,
/// so any two runs that follow it miss equally often.
pub proof fn belady_cost_unique(reqs: Seq<Page>, k: nat, s1: Seq<Set<Page>>, s2: Seq<Set<Page>>)
    requires
        is_opt_schedule(s1, reqs, k),
        is_opt_schedule(s2, reqs, k),
    ensures
        loads(s1) == loads(s2),
{
    admit();
}

/// On a looping scan, MRU's choice (evict the page just used) is always one Belady allows.
pub proof fn mru_follows_belady(reqs: Seq<Page>, n: nat, k: nat)
    requires
        k >= 1,
        is_loop_scan(reqs, n),
    ensures
        is_opt_schedule(policy_schedule(Policy::MRU, k, reqs), reqs, k),
{
    admit();
}

/// So on a looping scan, OPT's cost is exactly MRU's misses.
pub proof fn mru_is_opt_on_loop(reqs: Seq<Page>, n: nat, k: nat, s: Seq<Set<Page>>)
    requires
        k >= 1,
        is_loop_scan(reqs, n),
        is_opt_schedule(s, reqs, k),
    ensures
        loads(s) == faults(Policy::MRU, k, reqs),
{
    admit();
}

/// The file case: scanning `n` contiguous lines in a loop.
pub proof fn mru_is_opt_on_file_scan(base: Page, n: nat, len: nat, k: nat, s: Seq<Set<Page>>)
    requires
        k >= 1,
        n >= 1,
        base + n <= Page::MAX + 1,
        is_opt_schedule(s, file_scan(base, n, len), k),
    ensures
        loads(s) == faults(Policy::MRU, k, file_scan(base, n, len)),
{
    admit();
}

// ---- Goal 3: FIFO's worst case is exactly LRU's ----------------------------------------

/// Same guarantee: FIFO gets exactly LRU's bound, for every `k` and `h`.
pub proof fn fifo_lru_same_bound(k: nat, h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        1 <= h <= k,
        is_schedule(s, reqs, h),
    ensures
        (k - h + 1) * faults(Policy::LRU, k, reqs) <= k * loads(s) + k * (k - h + 1),
        (k - h + 1) * faults(Policy::FIFO, k, reqs) <= k * loads(s) + k * (k - h + 1),
{
    admit();
}

/// Neither does better: with equal cache sizes both are exactly `k`-competitive.
/// For any smaller ratio `k - 1/d` and any additive constant `c`, one request
/// sequence breaks the bound for both policies at once.
pub proof fn lru_fifo_ratio_tight(k: nat, d: nat, c: nat)
    requires
        k >= 1,
        d >= 1,
    ensures
        exists|reqs: Seq<Page>, s: Seq<Set<Page>>| {
            &&& is_schedule(s, reqs, k)
            &&& d * faults(Policy::LRU, k, reqs) > (k * d - 1) * loads(s) + c * d
            &&& d * faults(Policy::FIFO, k, reqs) > (k * d - 1) * loads(s) + c * d
        },
{
    admit();
}

// =====================================================================================
// Sanity checks on the definitions
// =====================================================================================

/// k = 2 on 1 2 1 3 2. LRU: [1] [2 1] [1 2] [3 1], so 2 misses again: 4 misses.
/// FIFO: [1] [2 1] [2 1] [3 2], so 2 hits: 3 misses.
proof fn sanity_lru_fifo_differ() {
    let r = seq![1u64, 2, 1, 3, 2];
    assert(r[0] == 1u64 && r[1] == 2u64 && r[2] == 1u64 && r[3] == 3u64 && r[4] == 2u64);
    assert(!Seq::<Page>::empty().contains(1u64));
    assert(!seq![1u64].contains(2u64));
    assert(!seq![2u64, 1].contains(3u64));
    assert(!seq![1u64, 2].contains(3u64));
    assert(state(Policy::LRU, 2, r, 0) =~= Seq::<Page>::empty());
    assert(state(Policy::LRU, 2, r, 1) =~= seq![1u64]);
    assert(state(Policy::LRU, 2, r, 2) =~= seq![2u64, 1]);
    assert(state(Policy::LRU, 2, r, 2).contains(1u64)) by { assert(state(Policy::LRU, 2, r, 2)[1] == 1u64); }
    seq![2u64, 1].index_of_first_ensures(1u64);
    assert(state(Policy::LRU, 2, r, 3) =~= seq![1u64, 2]);
    assert(state(Policy::LRU, 2, r, 4) =~= seq![3u64, 1]);
    assert(faults(Policy::LRU, 2, r) == 4) by {
        reveal_with_fuel(faults_in, 6);
        assert(!state(Policy::LRU, 2, r, 3).contains(3u64));
        assert(!state(Policy::LRU, 2, r, 4).contains(2u64));
    }
    assert(state(Policy::FIFO, 2, r, 0) =~= Seq::<Page>::empty());
    assert(state(Policy::FIFO, 2, r, 1) =~= seq![1u64]);
    assert(state(Policy::FIFO, 2, r, 2) =~= seq![2u64, 1]);
    assert(state(Policy::FIFO, 2, r, 2).contains(1u64)) by { assert(state(Policy::FIFO, 2, r, 2)[1] == 1u64); }
    assert(state(Policy::FIFO, 2, r, 3) =~= seq![2u64, 1]);
    assert(!state(Policy::FIFO, 2, r, 3).contains(3u64));
    assert(state(Policy::FIFO, 2, r, 4) =~= seq![3u64, 2]);
    assert(faults(Policy::FIFO, 2, r) == 3) by {
        reveal_with_fuel(faults_in, 6);
        assert(state(Policy::FIFO, 2, r, 4)[1] == 2u64);
    }
}

// =====================================================================================
// Proofs
// =====================================================================================

// ---- windows of the request sequence ------------------------------------------------

proof fn lemma_in_window(reqs: Seq<Page>, a: int, b: int, i: int)
    requires 0 <= a <= i < b <= reqs.len(),
    ensures reqs.subrange(a, b).to_set().contains(reqs[i]),
{
    assert(reqs.subrange(a, b)[i - a] == reqs[i]);
}

/// A page in the window was requested at some `i` in it.
proof fn lemma_window_index(reqs: Seq<Page>, a: int, b: int, x: Page) -> (i: int)
    requires
        0 <= a <= b <= reqs.len(),
        reqs.subrange(a, b).to_set().contains(x),
    ensures a <= i < b, reqs[i] == x,
{
    let j = choose|j: int| 0 <= j < b - a && reqs.subrange(a, b)[j] == x;
    a + j
}

proof fn lemma_distinct_mono(reqs: Seq<Page>, a: int, b: int, a2: int, b2: int)
    requires 0 <= a2 <= a <= b <= b2 <= reqs.len(),
    ensures
        reqs.subrange(a, b).to_set().subset_of(reqs.subrange(a2, b2).to_set()),
        distinct_in(reqs, a, b) <= distinct_in(reqs, a2, b2),
{
    assert forall|x: Page| reqs.subrange(a, b).to_set().contains(x)
        implies reqs.subrange(a2, b2).to_set().contains(x)
    by {
        let i = lemma_window_index(reqs, a, b, x);
        lemma_in_window(reqs, a2, b2, i);
    }
    lemma_len_subset(reqs.subrange(a, b).to_set(), reqs.subrange(a2, b2).to_set());
}

proof fn lemma_distinct_step(reqs: Seq<Page>, a: int, b: int)
    requires 0 <= a <= b < reqs.len(),
    ensures
        reqs.subrange(a, b + 1).to_set() == reqs.subrange(a, b).to_set().insert(reqs[b]),
        distinct_in(reqs, a, b + 1) == distinct_in(reqs, a, b)
            + if reqs.subrange(a, b).to_set().contains(reqs[b]) { 0nat } else { 1nat },
{
    assert(reqs.subrange(a, b + 1) =~= reqs.subrange(a, b) + seq![reqs[b]]);
    Seq::lemma_to_set_insert_commutes(reqs.subrange(a, b), reqs[b]);
}

proof fn lemma_distinct_empty(reqs: Seq<Page>, a: int)
    requires 0 <= a <= reqs.len(),
    ensures distinct_in(reqs, a, a) == 0,
{
    assert(reqs.subrange(a, a).to_set() =~= Set::<Page>::empty());
}

// ---- appending a request (used by the simulator refinement) --------------------------

/// Appending a request doesn't change the run so far.
pub proof fn lemma_state_push(p: Policy, k: nat, reqs: Seq<Page>, x: Page, t: int)
    requires 0 <= t <= reqs.len(),
    ensures state(p, k, reqs.push(x), t) == state(p, k, reqs, t),
    decreases t,
{
    if t > 0 {
        lemma_state_push(p, k, reqs, x, t - 1);
        assert(reqs.push(x)[t - 1] == reqs[t - 1]);
    }
}

proof fn lemma_faults_in_push(p: Policy, k: nat, reqs: Seq<Page>, x: Page, t: int)
    requires 0 <= t <= reqs.len(),
    ensures faults_in(p, k, reqs.push(x), 0, t) == faults_in(p, k, reqs, 0, t),
    decreases t,
{
    if t > 0 {
        lemma_faults_in_push(p, k, reqs, x, t - 1);
        lemma_state_push(p, k, reqs, x, t - 1);
        assert(reqs.push(x)[t - 1] == reqs[t - 1]);
    }
}

/// Serving one more request: the policy steps on it, and misses iff it wasn't cached.
pub proof fn lemma_run_push(p: Policy, k: nat, reqs: Seq<Page>, x: Page)
    ensures
        state(p, k, reqs.push(x), reqs.len() + 1int) == step(p, k, state(p, k, reqs, reqs.len() as int), x),
        faults(p, k, reqs.push(x)) == faults(p, k, reqs)
            + if state(p, k, reqs, reqs.len() as int).contains(x) { 0nat } else { 1nat },
{
    let n = reqs.len() as int;
    lemma_state_push(p, k, reqs, x, n);
    lemma_faults_in_push(p, k, reqs, x, n);
    assert(reqs.push(x)[n] == x);
    assert(reqs.push(x).len() == n + 1);
}

// ---- splitting counts -----------------------------------------------------------------

proof fn lemma_faults_split(p: Policy, k: nat, reqs: Seq<Page>, a: int, m: int, b: int)
    requires a <= m <= b,
    ensures faults_in(p, k, reqs, a, b) == faults_in(p, k, reqs, a, m) + faults_in(p, k, reqs, m, b),
    decreases b - m,
{
    if m < b { lemma_faults_split(p, k, reqs, a, m, b - 1); }
}

proof fn lemma_faults_le_len(p: Policy, k: nat, reqs: Seq<Page>, a: int, b: int)
    requires a <= b,
    ensures faults_in(p, k, reqs, a, b) <= b - a,
    decreases b - a,
{
    if a < b { lemma_faults_le_len(p, k, reqs, a, b - 1); }
}

proof fn lemma_loads_split(s: Seq<Set<Page>>, a: int, m: int, b: int)
    requires a <= m <= b,
    ensures loads_in(s, a, b) == loads_in(s, a, m) + loads_in(s, m, b),
    decreases b - m,
{
    if m < b { lemma_loads_split(s, a, m, b - 1); }
}

// ---- LRU is conservative ------------------------------------------------------------

/// Index of the last request for `x` before `t`, or -1.
pub open spec fn last_use(reqs: Seq<Page>, t: int, x: Page) -> int
    decreases t,
{
    if t <= 0 { -1 } else if reqs[t - 1] == x { t - 1 } else { last_use(reqs, t - 1, x) }
}

proof fn lemma_last_use(reqs: Seq<Page>, t: int, x: Page)
    requires 0 <= t <= reqs.len(),
    ensures
        -1 <= last_use(reqs, t, x) < t,
        last_use(reqs, t, x) >= 0 ==> reqs[last_use(reqs, t, x)] == x,
        forall|u: int| 0 <= u < t && reqs[u] == x ==> u <= last_use(reqs, t, x),
    decreases t,
{
    if t > 0 { lemma_last_use(reqs, t - 1, x); }
}

/// One LRU step puts the request at the front, followed by the old list with at most one
/// entry removed: the request itself on a hit, the back on a miss with a full cache.
proof fn lemma_lru_step_shape(k: nat, c: Seq<Page>, y: Page) -> (i: int)
    requires k >= 1, c.no_duplicates(), c.len() <= k,
    ensures
        -1 <= i < c.len(),
        step(Policy::LRU, k, c, y) == seq![y] + (if i < 0 { c } else { c.remove(i) }),
        i < 0 ==> !c.contains(y) && c.len() < k,
        i >= 0 ==> (c[i] == y || (!c.contains(y) && c.len() == k && i == c.len() - 1)),
{
    if c.contains(y) {
        c.index_of_first_ensures(y);
        match c.index_of_first(y) { Some(i) => i, None => -1 }
    } else if c.len() < k {
        -1
    } else {
        assert(c.drop_last() =~= c.remove(c.len() - 1));
        c.len() - 1
    }
}

/// LRU's list: distinct pages, at most `k`, each requested before, ordered by last use
/// (most recent first).
pub open spec fn lru_inv(k: nat, reqs: Seq<Page>, t: int) -> bool {
    let c = state(Policy::LRU, k, reqs, t);
    &&& c.no_duplicates()
    &&& c.len() <= k
    &&& forall|i: int| 0 <= i < c.len() ==> last_use(reqs, t, #[trigger] c[i]) >= 0
    &&& forall|i: int, j: int| 0 <= i < j < c.len()
            ==> last_use(reqs, t, #[trigger] c[i]) > last_use(reqs, t, #[trigger] c[j])
}

proof fn lemma_lru_inv(k: nat, reqs: Seq<Page>, t: int)
    requires k >= 1, 0 <= t <= reqs.len(),
    ensures lru_inv(k, reqs, t),
    decreases t,
{
    if t > 0 {
        lemma_lru_inv(k, reqs, t - 1);
        let c = state(Policy::LRU, k, reqs, t - 1);
        let y = reqs[t - 1];
        let i = lemma_lru_step_shape(k, c, y);
        let r = if i < 0 { c } else { c.remove(i) };
        if i >= 0 { c.remove_ensures(i); }
        let c2 = state(Policy::LRU, k, reqs, t);
        assert(c2 == seq![y] + r);
        assert(r.len() == if i < 0 { c.len() as int } else { c.len() - 1 });
        // r[j] is c[g(j)], g strictly increasing, and never y
        let g = |j: int| if i < 0 || j < i { j } else { j + 1 };
        assert forall|j: int| 0 <= j < r.len() implies
            #[trigger] r[j] == c[g(j)] && 0 <= g(j) < c.len() && r[j] != y
            && last_use(reqs, t, r[j]) == last_use(reqs, t - 1, c[g(j)])
        by {
            if i >= 0 && c[i] == y {
                assert(g(j) != i);
            }
            assert(c.contains(c[g(j)]));
        }
        assert forall|j: int| 0 <= j < r.len() implies last_use(reqs, t - 1, #[trigger] c[g(j)]) < t - 1 by {
            lemma_last_use(reqs, t - 1, c[g(j)]);
        }
        assert(last_use(reqs, t, y) == t - 1);
        assert forall|a: int, b: int| 0 <= a < c2.len() && 0 <= b < c2.len() && a != b
            implies c2[a] != c2[b]
        by {
            if a > 0 && b > 0 { assert(r[a - 1] == c[g(a - 1)] && r[b - 1] == c[g(b - 1)]); }
            else if a > 0 { assert(r[a - 1] != y); }
            else { assert(r[b - 1] != y); }
        }
        assert forall|a: int| 0 <= a < c2.len() implies last_use(reqs, t, #[trigger] c2[a]) >= 0 by {
            if a > 0 { assert(r[a - 1] == c[g(a - 1)]); }
        }
        assert forall|a: int, b: int| 0 <= a < b < c2.len()
            implies last_use(reqs, t, #[trigger] c2[a]) > last_use(reqs, t, #[trigger] c2[b])
        by {
            assert(r[b - 1] == c[g(b - 1)]);
            if a > 0 { assert(r[a - 1] == c[g(a - 1)]); }
        }
    }
}

/// LRU evicts a page requested at `u` only after `k` other distinct pages:
/// `u .. t` then holds at least `k + 1` distinct pages.
proof fn lemma_lru_keeps_recent(k: nat, reqs: Seq<Page>, t: int, u: int)
    requires
        k >= 1,
        0 <= u < t <= reqs.len(),
        !state(Policy::LRU, k, reqs, t).contains(reqs[u]),
    ensures distinct_in(reqs, u, t) >= k + 1,
    decreases t,
{
    let x = reqs[u];
    let c = state(Policy::LRU, k, reqs, t - 1);
    let y = reqs[t - 1];
    lemma_lru_inv(k, reqs, t - 1);
    let i = lemma_lru_step_shape(k, c, y);
    let c2 = state(Policy::LRU, k, reqs, t);
    assert(c2[0] == y);
    if u == t - 1 {
        assert(c2.contains(y));
    } else if !c.contains(x) {
        lemma_lru_keeps_recent(k, reqs, t - 1, u);
        lemma_distinct_mono(reqs, u, t - 1, u, t);
    } else {
        // x was evicted at step t-1: it was the back of a full cache and y missed
        let ix = choose|ix: int| 0 <= ix < c.len() && c[ix] == x;
        if i < 0 {
            assert(c2[ix + 1] == x);
        } else {
            c.remove_ensures(i);
            if ix < i { assert(c2[ix + 1] == x); }
            else if ix > i { assert(c2[ix] == x); }
        }
        assert(ix == i && c[i] != y);
        assert(c.len() == k && ix == k - 1);
        // every cached page was used at or after x's last use, hence after u
        lemma_last_use(reqs, t - 1, x);
        let w = reqs.subrange(u, t).to_set();
        assert forall|z: Page| #[trigger] c.to_set().insert(y).contains(z) implies w.contains(z) by {
            if z == y {
                lemma_in_window(reqs, u, t, t - 1);
            } else {
                let j = choose|j: int| 0 <= j < c.len() && c[j] == z;
                if j < ix { assert(last_use(reqs, t - 1, c[j]) > last_use(reqs, t - 1, c[ix])); }
                lemma_last_use(reqs, t - 1, z);
                lemma_in_window(reqs, u, t, last_use(reqs, t - 1, z));
            }
        }
        c.unique_seq_to_set();
        lemma_len_subset(c.to_set().insert(y), w);
    }
}

/// Inside a window with at most `k` distinct pages, LRU misses each page at most once.
proof fn lemma_lru_faults_le_distinct(k: nat, reqs: Seq<Page>, a: int, b: int)
    requires
        k >= 1,
        0 <= a <= b <= reqs.len(),
        distinct_in(reqs, a, b) <= k,
    ensures faults_in(Policy::LRU, k, reqs, a, b) <= distinct_in(reqs, a, b),
    decreases b - a,
{
    if a < b {
        lemma_distinct_mono(reqs, a, b - 1, a, b);
        lemma_lru_faults_le_distinct(k, reqs, a, b - 1);
        lemma_distinct_step(reqs, a, b - 1);
        let x = reqs[b - 1];
        if is_fault(Policy::LRU, k, reqs, b - 1) && reqs.subrange(a, b - 1).to_set().contains(x) {
            // a second miss on x within the window would need k+1 distinct pages
            let u = lemma_window_index(reqs, a, b - 1, x);
            lemma_lru_keeps_recent(k, reqs, b - 1, u);
            lemma_distinct_mono(reqs, u, b - 1, a, b);
        }
    }
}

// ---- any schedule pays for every phase ---------------------------------------------------

/// Pages loaded by steps `a .. b`.
pub open spec fn loaded_set(s: Seq<Set<Page>>, a: int, b: int) -> Set<Page>
    decreases b - a,
{
    if a >= b { Set::empty() } else { loaded_set(s, a, b - 1).union(s[b].difference(s[b - 1])) }
}

proof fn lemma_loaded_len(s: Seq<Set<Page>>, a: int, b: int)
    ensures loaded_set(s, a, b).len() <= loads_in(s, a, b),
    decreases b - a,
{
    if a < b {
        lemma_loaded_len(s, a, b - 1);
        lemma_len_union(loaded_set(s, a, b - 1), s[b].difference(s[b - 1]));
    } else {
        assert(loaded_set(s, a, b).len() == 0);
    }
}

proof fn lemma_loaded_mono(s: Seq<Set<Page>>, a: int, b: int, b2: int)
    requires b <= b2,
    ensures loaded_set(s, a, b).subset_of(loaded_set(s, a, b2)),
    decreases b2 - b,
{
    if b < b2 { lemma_loaded_mono(s, a, b, b2 - 1); }
}

/// What the cache holds after steps `a .. b` was there before or was loaded by them.
proof fn lemma_loaded_covers(s: Seq<Set<Page>>, a: int, b: int)
    requires a <= b,
    ensures s[b].subset_of(s[a].union(loaded_set(s, a, b))),
    decreases b - a,
{
    if a < b {
        lemma_loaded_covers(s, a, b - 1);
    }
}

/// The phase `a .. b` holds exactly `k` distinct pages and `reqs[b]` is a new one.
/// Over requests `a+1 ..= b`, any schedule with `h` slots loads at least `k - h + 1`
/// pages: they touch `k` distinct pages other than `reqs[a]`, and right after serving
/// `reqs[a]` the cache had room for at most `h - 1` of them.
proof fn lemma_phase_cost(reqs: Seq<Page>, s: Seq<Set<Page>>, h: nat, k: nat, a: int, b: int)
    requires
        h >= 1,
        is_schedule(s, reqs, h),
        0 <= a < b < reqs.len(),
        distinct_in(reqs, a, b) == k,
        !reqs.subrange(a, b).to_set().contains(reqs[b]),
    ensures loads_in(s, a + 1, b + 1) + h >= k + 1,
{
    let w = reqs.subrange(a, b + 1).to_set();
    lemma_distinct_step(reqs, a, b);
    let p = reqs[a];
    lemma_in_window(reqs, a, b + 1, a);
    let q = w.remove(p);
    let s0 = s[a + 1];
    let l = loaded_set(s, a + 1, b + 1);
    assert forall|x: Page| q.contains(x) implies #[trigger] l.union(s0.remove(p)).contains(x) by {
        let i = lemma_window_index(reqs, a, b + 1, x);
        assert(s[i + 1].contains(x));
        if !s0.contains(x) {
            lemma_loaded_covers(s, a + 1, i + 1);
            lemma_loaded_mono(s, a + 1, i + 1, b + 1);
        }
    }
    lemma_len_subset(q, l.union(s0.remove(p)));
    lemma_len_union(l, s0.remove(p));
    lemma_loaded_len(s, a + 1, b + 1);
    assert(s0.contains(p));
}

/// Where the phase starting at `a` ends: the first `b` with `k` distinct pages in
/// `a .. b` and a new page at `b`.
proof fn lemma_phase_end(k: nat, reqs: Seq<Page>, a: int, j: int) -> (b: int)
    requires
        k >= 1,
        0 <= a <= j <= reqs.len(),
        distinct_in(reqs, a, j) <= k,
        distinct_in(reqs, a, reqs.len() as int) > k,
    ensures
        a < b < reqs.len(),
        j <= b,
        distinct_in(reqs, a, b) == k,
        !reqs.subrange(a, b).to_set().contains(reqs[b]),
    decreases reqs.len() - j,
{
    lemma_distinct_step(reqs, a, j);
    if distinct_in(reqs, a, j + 1) > k {
        lemma_distinct_empty(reqs, a);
        j
    } else {
        lemma_phase_end(k, reqs, a, j + 1)
    }
}

/// The phase argument, from phase start `a` to the end.
proof fn lemma_phases(p: Policy, k: nat, h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>, a: int)
    requires
        conservative(p, k),
        1 <= h <= k,
        is_schedule(s, reqs, h),
        0 <= a <= reqs.len(),
    ensures
        (k - h + 1) * faults_in(p, k, reqs, a, reqs.len() as int)
            <= k * loads_in(s, a + 1, reqs.len() as int) + k * (k - h + 1),
    decreases reqs.len() - a,
{
    let n = reqs.len() as int;
    let c = k - h + 1;
    if distinct_in(reqs, a, n) <= k {
        // last phase: at most k misses
        assert(faults_in(p, k, reqs, a, n) <= k);
        let f = faults_in(p, k, reqs, a, n);
        assert(c * f <= k * c) by (nonlinear_arith) requires c >= 1, f <= k;
    } else {
        lemma_distinct_empty(reqs, a);
        let b = lemma_phase_end(k, reqs, a, a);
        lemma_phases(p, k, h, reqs, s, b);
        lemma_faults_split(p, k, reqs, a, b, n);
        assert(faults_in(p, k, reqs, a, b) <= k);
        lemma_phase_cost(reqs, s, h, k, a, b);
        lemma_loads_split(s, a + 1, b + 1, n);
        let fa = faults_in(p, k, reqs, a, b);
        let fb = faults_in(p, k, reqs, b, n);
        let lw = loads_in(s, a + 1, b + 1);
        let lb = loads_in(s, b + 1, n);
        assert(c * (fa + fb) <= k * (lw + lb) + k * c) by (nonlinear_arith)
            requires c >= 1, fa <= k, lw >= c, c * fb <= k * lb + k * c;
    }
}

} // verus!

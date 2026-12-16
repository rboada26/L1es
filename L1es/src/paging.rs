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
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_mod_bound, lemma_small_mod};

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
/// (Needs `k >= 1`: with no slots the request can't be cached, which `is_schedule` demands.)
pub proof fn policy_is_schedule(p: Policy, k: nat, reqs: Seq<Page>)
    requires k >= 1,
    ensures
        is_schedule(policy_schedule(p, k, reqs), reqs, k),
        loads(policy_schedule(p, k, reqs)) == faults(p, k, reqs),
{
    let s = policy_schedule(p, k, reqs);
    assert(s[0] =~= Set::<Page>::empty());
    assert forall|t: int| #![trigger s[t]] 0 <= t < s.len() implies s[t].len() <= k by {
        lemma_state_inv(p, k, reqs, t);
        state(p, k, reqs, t).unique_seq_to_set();
    }
    assert forall|t: int| 0 <= t < reqs.len() implies #[trigger] s[t + 1].contains(reqs[t]) by {
        lemma_state_inv(p, k, reqs, t);
        lemma_step(p, k, state(p, k, reqs, t), reqs[t]);
        assert(state(p, k, reqs, t + 1) == step(p, k, state(p, k, reqs, t), reqs[t]));
    }
    lemma_policy_loads(p, k, reqs, reqs.len() as int);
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
    requires k >= 1,
    ensures conservative(Policy::FIFO, k),
{
    assert forall|reqs: Seq<Page>, a: int, b: int|
        0 <= a <= b <= reqs.len() && #[trigger] distinct_in(reqs, a, b) <= k
        implies #[trigger] faults_in(Policy::FIFO, k, reqs, a, b) <= k
    by {
        // more than k misses would be on more than k distinct pages
        lemma_fifo_fault_pages(k, reqs, a, b);
        lemma_fault_pages_in_window(Policy::FIFO, k, reqs, a, b);
        lemma_len_subset(fault_pages(Policy::FIFO, k, reqs, a, b), reqs.subrange(a, b).to_set());
    }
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
    lemma_belady_loads(reqs, k, s1, s2, reqs.len() as int);
}

/// On a looping scan, MRU's choice (evict the page just used) is always one Belady allows.
pub proof fn mru_follows_belady(reqs: Seq<Page>, n: nat, k: nat)
    requires
        k >= 1,
        is_loop_scan(reqs, n),
    ensures
        is_opt_schedule(policy_schedule(Policy::MRU, k, reqs), reqs, k),
{
    let s = policy_schedule(Policy::MRU, k, reqs);
    policy_is_schedule(Policy::MRU, k, reqs);
    assert forall|t: int| 0 <= t < reqs.len() implies #[trigger] belady_step(reqs, k, t, s[t], s[t + 1]) by {
        let c = state(Policy::MRU, k, reqs, t);
        let x = reqs[t];
        lemma_state_inv(Policy::MRU, k, reqs, t);
        lemma_step(Policy::MRU, k, c, x);
        c.unique_seq_to_set();
        assert(s[t] == c.to_set());
        assert(s[t + 1] == step(Policy::MRU, k, c, x).to_set());
        if !c.contains(x) && c.len() >= k {
            // MRU evicts the page just requested, whose next use is a whole loop away
            let y = c[0];
            assert(y == reqs[t - 1]);
            assert forall|z: Page| s[t].contains(z)
                implies next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, y)
            by { lemma_loop_victim(reqs, n, t, z); }
            assert(s[t + 1] == s[t].remove(y).insert(x));
        }
    }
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
    mru_follows_belady(reqs, n, k);
    belady_cost_unique(reqs, k, s, policy_schedule(Policy::MRU, k, reqs));
    policy_is_schedule(Policy::MRU, k, reqs);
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
    lemma_file_scan_loop(base, n, len);
    mru_is_opt_on_loop(file_scan(base, n, len), n, k, s);
}

// ---- Goal 3: FIFO's worst case is exactly LRU's ----------------------------------------

/// Goal 1 for FIFO: with `2h` slots it misses at most twice as often as any algorithm
/// with `h` slots, plus `2h`.
pub proof fn fifo_2_competitive(h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        h >= 1,
        is_schedule(s, reqs, h),
    ensures
        faults(Policy::FIFO, 2 * h, reqs) <= 2 * loads(s) + 2 * h,
{
    let k = 2 * h;
    fifo_conservative(k);
    conservative_competitive(Policy::FIFO, k, h, reqs, s);
    let f = faults(Policy::FIFO, k, reqs);
    let l = loads(s);
    assert(f <= 2 * l + 2 * h) by (nonlinear_arith)
        requires h >= 1, (h + 1) * f <= 2 * h * l + 2 * h * (h + 1);
}

/// Same guarantee: FIFO gets exactly LRU's bound, for every `k` and `h`.
pub proof fn fifo_lru_same_bound(k: nat, h: nat, reqs: Seq<Page>, s: Seq<Set<Page>>)
    requires
        1 <= h <= k,
        is_schedule(s, reqs, h),
    ensures
        (k - h + 1) * faults(Policy::LRU, k, reqs) <= k * loads(s) + k * (k - h + 1),
        (k - h + 1) * faults(Policy::FIFO, k, reqs) <= k * loads(s) + k * (k - h + 1),
{
    lru_conservative(k);
    fifo_conservative(k);
    conservative_competitive(Policy::LRU, k, h, reqs, s);
    conservative_competitive(Policy::FIFO, k, h, reqs, s);
}

/// Neither does better: with equal cache sizes both are exactly `k`-competitive.
/// For any smaller ratio `k - 1/d` and any additive constant `c`, one request
/// sequence breaks the bound for both policies at once.
pub proof fn lru_fifo_ratio_tight(k: nat, d: nat, c: nat)
    requires
        k >= 1,
        k <= u64::MAX, // the sequence uses k + 1 distinct pages
        d >= 1,
    ensures
        exists|reqs: Seq<Page>, s: Seq<Set<Page>>| {
            &&& is_schedule(s, reqs, k)
            &&& d * faults(Policy::LRU, k, reqs) > (k * d - 1) * loads(s) + c * d
            &&& d * faults(Policy::FIFO, k, reqs) > (k * d - 1) * loads(s) + c * d
        },
{
    // m blocks of k requests through k + 1 pages: LRU and FIFO miss k m times, the
    // offline schedule loads k pages, then one per later block
    let m = k * k * d + c * d + 1;
    let n = k * m;
    let reqs = cyclic(k, n);
    let s = cyclic_schedule(k, n);
    lemma_cyclic_schedule(k, n);
    lemma_cyclic_faults(Policy::LRU, k, n);
    lemma_cyclic_faults(Policy::FIFO, k, n);
    assert(n >= 1 && n - 1 == (m - 1) * k + (k - 1)) by (nonlinear_arith)
        requires k >= 1, m >= 1, n == k * m;
    lemma_fundamental_div_mod_converse(n - 1, k as int, m - 1, k - 1);
    let l = loads(s);
    assert(l <= k + m - 1);
    assert(k * d >= 1) by (nonlinear_arith) requires k >= 1, d >= 1;
    assert((k * d - 1) * l <= (k * d - 1) * (k + m - 1)) by (nonlinear_arith)
        requires k * d >= 1, l <= k + m - 1;
    assert(d * n == (k * d - 1) * (k + m - 1) + c * d + k * d + k) by (nonlinear_arith)
        requires n == k * m, m == k * k * d + c * d + 1;
    assert(is_schedule(s, reqs, k));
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

// ---- FIFO is conservative ------------------------------------------------------------

/// Pages the policy missed on in `a .. b`.
pub open spec fn fault_pages(p: Policy, k: nat, reqs: Seq<Page>, a: int, b: int) -> Set<Page>
    decreases b - a,
{
    if a >= b {
        Set::empty()
    } else if is_fault(p, k, reqs, b - 1) {
        fault_pages(p, k, reqs, a, b - 1).insert(reqs[b - 1])
    } else {
        fault_pages(p, k, reqs, a, b - 1)
    }
}

/// `x` is among the first `n` entries of `c`.
pub open spec fn in_front(c: Seq<Page>, n: int, x: Page) -> bool {
    exists|i: int| 0 <= i < n && i < c.len() && c[i] == x
}

proof fn lemma_fault_pages_in_window(p: Policy, k: nat, reqs: Seq<Page>, a: int, b: int)
    requires 0 <= a <= b <= reqs.len(),
    ensures fault_pages(p, k, reqs, a, b).subset_of(reqs.subrange(a, b).to_set()),
    decreases b - a,
{
    if a < b {
        lemma_fault_pages_in_window(p, k, reqs, a, b - 1);
        lemma_distinct_mono(reqs, a, b - 1, a, b);
        lemma_in_window(reqs, a, b, b - 1);
    }
}

proof fn lemma_fifo_len(k: nat, reqs: Seq<Page>, t: int)
    ensures state(Policy::FIFO, k, reqs, t).len() <= k,
    decreases t,
{
    if t > 0 { lemma_fifo_len(k, reqs, t - 1); }
}

/// FIFO only changes its list by inserting at the front on a miss. So after `m <= k`
/// misses since `a`, every page missed on since `a` is still among the first `m` entries.
proof fn lemma_fifo_keeps(k: nat, reqs: Seq<Page>, a: int, t: int)
    requires
        k >= 1,
        0 <= a <= t <= reqs.len(),
        faults_in(Policy::FIFO, k, reqs, a, t) <= k,
    ensures
        forall|x: Page| #[trigger] fault_pages(Policy::FIFO, k, reqs, a, t).contains(x)
            ==> in_front(state(Policy::FIFO, k, reqs, t), faults_in(Policy::FIFO, k, reqs, a, t) as int, x),
    decreases t - a,
{
    if a < t {
        lemma_fifo_keeps(k, reqs, a, t - 1);
        lemma_fifo_len(k, reqs, t - 1);
        let c = state(Policy::FIFO, k, reqs, t - 1);
        let c2 = state(Policy::FIFO, k, reqs, t);
        let y = reqs[t - 1];
        let m = faults_in(Policy::FIFO, k, reqs, a, t - 1) as int;
        if is_fault(Policy::FIFO, k, reqs, t - 1) {
            assert(c2 == seq![y] + (if c.len() < k { c } else { c.drop_last() }));
            assert forall|x: Page| #[trigger] fault_pages(Policy::FIFO, k, reqs, a, t).contains(x)
                implies in_front(c2, m + 1, x)
            by {
                if x == y {
                    assert(c2[0] == y);
                } else {
                    assert(fault_pages(Policy::FIFO, k, reqs, a, t - 1).contains(x));
                    let i = choose|i: int| 0 <= i < m && i < c.len() && c[i] == x;
                    assert(c2[i + 1] == x);
                }
            }
        } else {
            assert(c2 == c);
            assert(fault_pages(Policy::FIFO, k, reqs, a, t) == fault_pages(Policy::FIFO, k, reqs, a, t - 1));
        }
    } else {
        assert(fault_pages(Policy::FIFO, k, reqs, a, t) == Set::<Page>::empty());
    }
}

/// While FIFO has missed at most `k` times since `a`, its misses were on distinct pages.
proof fn lemma_fifo_fault_pages(k: nat, reqs: Seq<Page>, a: int, t: int)
    requires
        k >= 1,
        0 <= a <= t <= reqs.len(),
    ensures
        faults_in(Policy::FIFO, k, reqs, a, t) <= k
            ==> fault_pages(Policy::FIFO, k, reqs, a, t).len() == faults_in(Policy::FIFO, k, reqs, a, t),
        faults_in(Policy::FIFO, k, reqs, a, t) > k
            ==> fault_pages(Policy::FIFO, k, reqs, a, t).len() >= k + 1,
    decreases t - a,
{
    if a < t {
        lemma_fifo_fault_pages(k, reqs, a, t - 1);
        let f = fault_pages(Policy::FIFO, k, reqs, a, t - 1);
        let y = reqs[t - 1];
        if is_fault(Policy::FIFO, k, reqs, t - 1) && faults_in(Policy::FIFO, k, reqs, a, t - 1) <= k {
            // a page missed on since `a` would still be cached, so `y` is new
            lemma_fifo_keeps(k, reqs, a, t - 1);
            if f.contains(y) {
                let c = state(Policy::FIFO, k, reqs, t - 1);
                let i = choose|i: int| 0 <= i < faults_in(Policy::FIFO, k, reqs, a, t - 1)
                    && i < c.len() && c[i] == y;
                assert(c.contains(y));
            }
        }
    } else {
        assert(fault_pages(Policy::FIFO, k, reqs, a, t).len() == 0);
    }
}

// ---- the lower bound: cycling through k + 1 pages --------------------------------------

/// `n` requests cycling through the `k + 1` pages `0, 1, ..., k, 0, 1, ...`.
pub open spec fn cyclic(k: nat, n: nat) -> Seq<Page> {
    Seq::new(n, |t: int| (t % ((k + 1) as int)) as Page)
}

/// LRU's and FIFO's list before request `t` of `cyclic`: the last `min(t, k)` requests,
/// newest first.
pub open spec fn cyclic_state(k: nat, t: int) -> Seq<Page> {
    Seq::new(if t < k { t as nat } else { k }, |i: int| ((t - 1 - i) % ((k + 1) as int)) as Page)
}

/// The pages `0 ..= k`.
pub open spec fn all_pages(k: nat) -> Set<Page> {
    Seq::new(k + 1, |i: int| i as Page).to_set()
}

/// The page the offline schedule leaves out after serving request `t`: the one not
/// requested in `t`'s block of `k` requests.
pub open spec fn cyclic_hole(k: nat, t: int) -> Page {
    ((t / (k as int) * k + k) % ((k + 1) as int)) as Page
}

/// Holds all pages but one, and changes which one only every `k` requests.
pub open spec fn cyclic_schedule(k: nat, n: nat) -> Seq<Set<Page>> {
    Seq::new(n + 1, |t: int| if t == 0 { Set::empty() } else { all_pages(k).remove(cyclic_hole(k, t - 1)) })
}

proof fn lemma_mod_ne(a: int, b: int, m: int)
    requires m > 0, 0 <= a < b < a + m,
    ensures a % m != b % m,
{
    lemma_fundamental_div_mod(a, m);
    lemma_fundamental_div_mod(b, m);
    let q = b / m - a / m;
    if a % m == b % m {
        assert(b - a == m * q) by (nonlinear_arith)
            requires a == m * (a / m) + a % m, b == m * (b / m) + b % m, a % m == b % m, q == b / m - a / m;
        if q <= 0 {
            assert(m * q <= 0) by (nonlinear_arith) requires m > 0, q <= 0;
        } else {
            assert(m * q >= m) by (nonlinear_arith) requires m > 0, q >= 1;
        }
    }
}

/// The request at `t` is none of the previous `k`.
proof fn lemma_cyclic_miss(k: nat, t: int)
    requires k >= 1, k <= u64::MAX, t >= 0,
    ensures !cyclic_state(k, t).contains((t % ((k + 1) as int)) as Page),
{
    let c = cyclic_state(k, t);
    let y = (t % ((k + 1) as int)) as Page;
    lemma_mod_bound(t, ((k + 1) as int));
    assert forall|i: int| 0 <= i < c.len() implies c[i] != y by {
        lemma_mod_ne(t - 1 - i, t, ((k + 1) as int));
        lemma_mod_bound(t - 1 - i, ((k + 1) as int));
    }
}

proof fn lemma_cyclic_run(p: Policy, k: nat, n: nat, t: int)
    requires
        p == Policy::LRU || p == Policy::FIFO,
        k >= 1, k <= u64::MAX,
        0 <= t <= n,
    ensures
        state(p, k, cyclic(k, n), t) == cyclic_state(k, t),
        faults_in(p, k, cyclic(k, n), 0, t) == t,
    decreases t,
{
    if t > 0 {
        lemma_cyclic_run(p, k, n, t - 1);
        let c = cyclic_state(k, t - 1);
        let y = cyclic(k, n)[t - 1];
        assert(y == ((t - 1) % ((k + 1) as int)) as Page);
        lemma_cyclic_miss(k, t - 1);
        let c2 = if c.len() < k { seq![y] + c } else { seq![y] + c.drop_last() };
        assert(state(p, k, cyclic(k, n), t) == c2);
        assert(c2 =~= cyclic_state(k, t));
    }
}

/// LRU and FIFO miss on every request of `cyclic`.
proof fn lemma_cyclic_faults(p: Policy, k: nat, n: nat)
    requires p == Policy::LRU || p == Policy::FIFO, k >= 1, k <= u64::MAX,
    ensures faults(p, k, cyclic(k, n)) == n,
{
    lemma_cyclic_run(p, k, n, n as int);
}

proof fn lemma_all_pages(k: nat)
    requires k <= u64::MAX,
    ensures
        all_pages(k).len() == k + 1,
        forall|x: int| 0 <= x <= k ==> #[trigger] all_pages(k).contains(x as Page),
{
    let q = Seq::new(k + 1, |i: int| i as Page);
    assert(q.no_duplicates());
    q.unique_seq_to_set();
    assert forall|x: int| 0 <= x <= k implies #[trigger] all_pages(k).contains(x as Page) by {
        assert(q[x] == x as Page);
    }
}

/// Requests in one block of `k` share a quotient by `k`, and the next request's
/// quotient is at most one more.
proof fn lemma_block(k: nat, t: int)
    requires k >= 1, t >= 1,
    ensures (t - 1) / (k as int) == t / (k as int) || t / (k as int) == (t - 1) / (k as int) + 1,
{
    lemma_fundamental_div_mod(t - 1, k as int);
    lemma_fundamental_div_mod(t, k as int);
    lemma_mod_bound(t - 1, k as int);
    lemma_mod_bound(t, k as int);
    let q0 = (t - 1) / (k as int);
    let q1 = t / (k as int);
    let d = q1 - q0;
    assert(k * d == 1 + (t - 1) % (k as int) - t % (k as int)) by (nonlinear_arith)
        requires t - 1 == k * q0 + (t - 1) % (k as int), t == k * q1 + t % (k as int), d == q1 - q0;
    if d < 0 {
        assert(k * d <= -(k as int)) by (nonlinear_arith) requires k >= 1, d <= -1;
    } else if d > 1 {
        assert(k * d >= 2 * k) by (nonlinear_arith) requires k >= 1, d >= 2;
    }
}

proof fn lemma_cyclic_schedule(k: nat, n: nat)
    requires k >= 1, k <= u64::MAX,
    ensures
        is_schedule(cyclic_schedule(k, n), cyclic(k, n), k),
        n >= 1 ==> loads(cyclic_schedule(k, n)) <= k + (n - 1) / (k as int),
{
    let s = cyclic_schedule(k, n);
    let r = cyclic(k, n);
    lemma_all_pages(k);
    assert forall|t: int| 0 <= t < s.len() implies #[trigger] s[t].len() <= k by {
        if t > 0 {
            lemma_mod_bound(((t - 1) / (k as int)) * k + k, ((k + 1) as int));
            assert(all_pages(k).contains(cyclic_hole(k, t - 1)));
        }
    }
    assert forall|t: int| 0 <= t < r.len() implies #[trigger] s[t + 1].contains(r[t]) by {
        // t = q k + m with m < k, and the hole is (q + 1) k: between 1 and k past t
        let q = t / (k as int);
        lemma_fundamental_div_mod(t, k as int);
        lemma_mod_bound(t, k as int);
        assert(q * k + k - t >= 1 && q * k + k - t <= k) by (nonlinear_arith)
            requires t == k * q + t % (k as int), 0 <= t % (k as int) < k;
        lemma_mod_ne(t, q * k + k, ((k + 1) as int));
        lemma_mod_bound(t, ((k + 1) as int));
        lemma_mod_bound(q * k + k, ((k + 1) as int));
        assert(all_pages(k).contains((t % ((k + 1) as int)) as Page));
    }
    if n >= 1 {
        lemma_cyclic_loads(k, n, n as int);
    }
}

/// Loading the first `k` pages, then one page per block.
proof fn lemma_cyclic_loads(k: nat, n: nat, t: int)
    requires k >= 1, k <= u64::MAX, 1 <= t <= n,
    ensures loads_in(cyclic_schedule(k, n), 0, t) <= k + (t - 1) / (k as int),
    decreases t,
{
    let s = cyclic_schedule(k, n);
    lemma_all_pages(k);
    if t == 1 {
        lemma_mod_bound(k as int, ((k + 1) as int));
        assert(cyclic_hole(k, 0) == ((0int / (k as int) * k + k) % ((k + 1) as int)) as Page);
        assert(s[1].difference(s[0]) =~= s[1]);
        assert(loads_in(s, 0, 0) == 0);
        assert(0int / (k as int) == 0);
    } else {
        lemma_cyclic_loads(k, n, t - 1);
        lemma_block(k, t - 1);
        let d = s[t].difference(s[t - 1]);
        if (t - 2) / (k as int) == (t - 1) / (k as int) {
            assert(cyclic_hole(k, t - 1) == cyclic_hole(k, t - 2));
            assert(d =~= Set::<Page>::empty());
        } else {
            let h = cyclic_hole(k, t - 2);
            assert(d.subset_of(Set::<Page>::empty().insert(h)));
            lemma_len_subset(d, Set::<Page>::empty().insert(h));
        }
    }
}

// ---- one step of a policy, as a set ---------------------------------------------------

/// The page a full cache evicts on a miss: the front (most recent) for MRU, the back
/// (least recently used, or oldest) for LRU and FIFO.
pub open spec fn victim(p: Policy, c: Seq<Page>) -> Page {
    match p { Policy::MRU => c[0], _ => c[c.len() - 1] }
}

/// One step keeps the list duplicate-free and within `k`, caches the request (at the
/// front, except on a FIFO hit), and changes the cached set only on a miss.
proof fn lemma_step(p: Policy, k: nat, c: Seq<Page>, x: Page)
    requires k >= 1, c.no_duplicates(), c.len() <= k,
    ensures ({
        let c2 = step(p, k, c, x);
        &&& c2.no_duplicates()
        &&& 1 <= c2.len() <= k
        &&& c2.contains(x)
        &&& p != Policy::FIFO ==> c2[0] == x
        &&& c.contains(x) ==> c2.to_set() == c.to_set()
        &&& !c.contains(x) && c.len() < k ==> c2.to_set() == c.to_set().insert(x)
        &&& !c.contains(x) && c.len() >= k ==> {
                &&& c.len() == k
                &&& c.contains(victim(p, c))
                &&& c2.to_set() == c.to_set().remove(victim(p, c)).insert(x)
            }
    }),
{
    let c2 = step(p, k, c, x);
    if c.contains(x) {
        if p != Policy::FIFO {
            c.index_of_first_ensures(x);
            let i = match c.index_of_first(x) { Some(i) => i, None => -1 };
            let r = c.remove(i);
            c.remove_ensures(i);
            assert(c2 == seq![x] + r);
            // r[j] is c[j] before i and c[j + 1] after: never x, and no repeats
            assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] != x by {
                if j < i { assert(r[j] == c[j]); } else { assert(r[j] == c[j + 1]); }
            }
            assert forall|a: int, b: int| 0 <= a < c2.len() && 0 <= b < c2.len() && a != b
                implies c2[a] != c2[b]
            by {
                if a > 0 && b > 0 {
                    let ga = if a - 1 < i { a - 1 } else { a };
                    let gb = if b - 1 < i { b - 1 } else { b };
                    assert(r[a - 1] == c[ga] && r[b - 1] == c[gb]);
                } else if a > 0 {
                    assert(r[a - 1] != x);
                } else {
                    assert(r[b - 1] != x);
                }
            }
            assert forall|z: Page| c2.contains(z) <==> c.contains(z) by {
                if c2.contains(z) {
                    let a = choose|a: int| 0 <= a < c2.len() && c2[a] == z;
                    if a > 0 {
                        if a - 1 < i { assert(c[a - 1] == z); } else { assert(c[a] == z); }
                    }
                }
                if c.contains(z) {
                    let m = choose|m: int| 0 <= m < c.len() && c[m] == z;
                    if m < i { assert(c2[m + 1] == z); }
                    else if m > i { assert(c2[m] == z); }
                    else { assert(c2[0] == z); }
                }
            }
            assert(c2.to_set() =~= c.to_set());
        }
        assert(c2.contains(x)) by {
            if p != Policy::FIFO { assert(c2[0] == x); }
        }
    } else if c.len() < k {
        assert(c2 == seq![x] + c);
        assert(c2[0] == x);
        assert forall|a: int, b: int| 0 <= a < c2.len() && 0 <= b < c2.len() && a != b
            implies c2[a] != c2[b]
        by {
            if a == 0 { assert(c[b - 1] != x); }
            else if b == 0 { assert(c[a - 1] != x); }
            else { assert(c2[a] == c[a - 1] && c2[b] == c[b - 1]); }
        }
        assert forall|z: Page| c2.contains(z) <==> (c.contains(z) || z == x) by {
            if c2.contains(z) {
                let a = choose|a: int| 0 <= a < c2.len() && c2[a] == z;
                if a > 0 { assert(c[a - 1] == z); }
            }
            if c.contains(z) {
                let m = choose|m: int| 0 <= m < c.len() && c[m] == z;
                assert(c2[m + 1] == z);
            }
        }
        assert(c2.to_set() =~= c.to_set().insert(x));
    } else {
        let v = victim(p, c);
        let r = match p { Policy::MRU => c.drop_first(), _ => c.drop_last() };
        let off: int = match p { Policy::MRU => 1, _ => 0 };
        assert(c2 == seq![x] + r);
        assert(c2[0] == x);
        assert(c.contains(v)) by {
            match p { Policy::MRU => { assert(c[0] == v); }, _ => { assert(c[c.len() - 1] == v); } }
        }
        // r[j] == c[j + off], and r is c without v
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] == c[j + off] by {}
        assert forall|a: int, b: int| 0 <= a < c2.len() && 0 <= b < c2.len() && a != b
            implies c2[a] != c2[b]
        by {
            if a == 0 { assert(r[b - 1] == c[b - 1 + off]); }
            else if b == 0 { assert(r[a - 1] == c[a - 1 + off]); }
            else { assert(r[a - 1] == c[a - 1 + off] && r[b - 1] == c[b - 1 + off]); }
        }
        assert forall|z: Page| c2.contains(z) <==> ((c.contains(z) && z != v) || z == x) by {
            if c2.contains(z) {
                let a = choose|a: int| 0 <= a < c2.len() && c2[a] == z;
                if a > 0 {
                    assert(r[a - 1] == c[a - 1 + off]);
                    match p {
                        Policy::MRU => { assert(c[0] == v); },
                        _ => { assert(c[c.len() - 1] == v); },
                    }
                }
            }
            if c.contains(z) && z != v {
                let m = choose|m: int| 0 <= m < c.len() && c[m] == z;
                match p {
                    Policy::MRU => { assert(m != 0); assert(c2[m] == r[m - 1]); },
                    _ => { assert(m != c.len() - 1); assert(c2[m + 1] == r[m]); },
                }
            }
        }
        assert(c2.to_set() =~= c.to_set().remove(v).insert(x));
    }
}

/// A policy's list is duplicate-free, within `k`, holds only pages already requested, and
/// (for LRU and MRU) starts with the last request.
proof fn lemma_state_inv(p: Policy, k: nat, reqs: Seq<Page>, t: int)
    requires k >= 1, 0 <= t <= reqs.len(),
    ensures
        state(p, k, reqs, t).no_duplicates(),
        state(p, k, reqs, t).len() <= k,
        state(p, k, reqs, t).to_set().subset_of(reqs.subrange(0, t).to_set()),
        t == 0 ==> state(p, k, reqs, t).len() == 0,
        t >= 1 ==> state(p, k, reqs, t).len() >= 1,
        t >= 1 && p != Policy::FIFO ==> state(p, k, reqs, t)[0] == reqs[t - 1],
    decreases t,
{
    if t > 0 {
        lemma_state_inv(p, k, reqs, t - 1);
        let c = state(p, k, reqs, t - 1);
        let x = reqs[t - 1];
        lemma_step(p, k, c, x);
        lemma_distinct_step(reqs, 0, t - 1);
        let c2 = state(p, k, reqs, t);
        assert(c2 == step(p, k, c, x));
        assert forall|z: Page| c2.to_set().contains(z) implies reqs.subrange(0, t).to_set().contains(z) by {
            assert(c.to_set().insert(x).contains(z));
        }
    } else {
        assert(state(p, k, reqs, t).to_set() =~= Set::<Page>::empty());
    }
}

/// Pages a policy loads (its schedule's cost) over the first `t` requests are its misses.
proof fn lemma_policy_loads(p: Policy, k: nat, reqs: Seq<Page>, t: int)
    requires k >= 1, 0 <= t <= reqs.len(),
    ensures loads_in(policy_schedule(p, k, reqs), 0, t) == faults_in(p, k, reqs, 0, t),
    decreases t,
{
    if t > 0 {
        lemma_policy_loads(p, k, reqs, t - 1);
        let s = policy_schedule(p, k, reqs);
        let c = state(p, k, reqs, t - 1);
        let x = reqs[t - 1];
        lemma_state_inv(p, k, reqs, t - 1);
        lemma_step(p, k, c, x);
        assert(s[t] == step(p, k, c, x).to_set());
        assert(s[t - 1] == c.to_set());
        if c.contains(x) {
            assert(s[t].difference(s[t - 1]) =~= Set::<Page>::empty());
        } else {
            assert(s[t].difference(s[t - 1]) =~= Set::<Page>::empty().insert(x));
        }
    }
}

// ---- next uses --------------------------------------------------------------------------

proof fn lemma_next_use(reqs: Seq<Page>, t: int, x: Page)
    requires 0 <= t <= reqs.len(),
    ensures
        t <= next_use(reqs, t, x) <= reqs.len(),
        next_use(reqs, t, x) < reqs.len() ==> reqs[next_use(reqs, t, x)] == x,
        forall|m: int| t <= m < next_use(reqs, t, x) ==> #[trigger] reqs[m] != x,
    decreases reqs.len() - t,
{
    if t < reqs.len() && reqs[t] != x { lemma_next_use(reqs, t + 1, x); }
}

/// A page live after request `t` was live before it.
proof fn lemma_next_use_step(reqs: Seq<Page>, t: int, z: Page)
    requires 0 <= t < reqs.len(),
    ensures next_use(reqs, t, z) <= next_use(reqs, t + 1, z),
{
    lemma_next_use(reqs, t + 1, z);
}

// ---- all Belady runs cost the same ------------------------------------------------------

/// Same size, and the same pages among those requested again from `t` on.
pub open spec fn agree_live(reqs: Seq<Page>, t: int, a: Set<Page>, b: Set<Page>) -> bool {
    &&& a.len() == b.len()
    &&& forall|z: Page| #![trigger a.contains(z)] #![trigger b.contains(z)]
            next_use(reqs, t, z) < reqs.len() ==> (a.contains(z) <==> b.contains(z))
}

/// A Belady step loads one page on a miss and none on a hit.
proof fn lemma_belady_load(reqs: Seq<Page>, k: nat, s: Seq<Set<Page>>, t: int)
    requires is_opt_schedule(s, reqs, k), 0 <= t < reqs.len(),
    ensures s[t + 1].difference(s[t]).len() == if s[t].contains(reqs[t]) { 0nat } else { 1nat },
{
    assert(belady_step(reqs, k, t, s[t], s[t + 1]));
    let x = reqs[t];
    if s[t].contains(x) {
        assert(s[t + 1].difference(s[t]) =~= Set::<Page>::empty());
    } else if s[t].len() < k {
        assert(s[t + 1].difference(s[t]) =~= Set::<Page>::empty().insert(x));
    } else {
        let y = choose|y: Page| #![trigger s[t].remove(y)]
            s[t].contains(y)
            && (forall|z: Page| s[t].contains(z) ==> next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, y))
            && s[t + 1] == s[t].remove(y).insert(x);
        assert(s[t + 1].difference(s[t]) =~= Set::<Page>::empty().insert(x));
    }
}

/// Two caches that agree on live pages pick the same Belady victim when one of them
/// picks a live page: a live farthest page has a unique next use, so it is unique.
proof fn lemma_belady_victims(reqs: Seq<Page>, t: int, a: Set<Page>, b: Set<Page>, ya: Page, yb: Page)
    requires
        0 <= t < reqs.len(),
        agree_live(reqs, t, a, b),
        a.contains(ya),
        b.contains(yb),
        forall|z: Page| a.contains(z) ==> next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, ya),
        forall|z: Page| b.contains(z) ==> next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, yb),
        next_use(reqs, t + 1, ya) < reqs.len(),
    ensures ya == yb,
{
    lemma_next_use(reqs, t + 1, ya);
    lemma_next_use(reqs, t + 1, yb);
    if !a.contains(yb) {
        // every page of `a` is live (its next use is at most ya's), so it is in `b`,
        // and `b` also holds yb: `b` would be bigger than `a`
        assert forall|z: Page| a.contains(z) implies b.remove(yb).contains(z) by {
            lemma_next_use_step(reqs, t, z);
        }
        lemma_len_subset(a, b.remove(yb));
    }
    lemma_next_use_step(reqs, t, ya);
    assert(b.contains(ya));
}

proof fn lemma_belady_agree(reqs: Seq<Page>, k: nat, s1: Seq<Set<Page>>, s2: Seq<Set<Page>>, t: int)
    requires
        is_opt_schedule(s1, reqs, k),
        is_opt_schedule(s2, reqs, k),
        0 <= t <= reqs.len(),
    ensures agree_live(reqs, t, s1[t], s2[t]),
    decreases t,
{
    if t > 0 {
        let u = t - 1;
        lemma_belady_agree(reqs, k, s1, s2, u);
        let x = reqs[u];
        let a = s1[u];
        let b = s2[u];
        let a2 = s1[u + 1];
        let b2 = s2[u + 1];
        assert(belady_step(reqs, k, u, a, a2));
        assert(belady_step(reqs, k, u, b, b2));
        assert(next_use(reqs, u, x) == u);
        assert(a.contains(x) <==> b.contains(x));
        if a.contains(x) {
            assert forall|z: Page| #![trigger a2.contains(z)] #![trigger b2.contains(z)]
                next_use(reqs, t, z) < reqs.len() implies (a2.contains(z) <==> b2.contains(z))
            by { lemma_next_use_step(reqs, u, z); }
        } else if a.len() < k {
            assert forall|z: Page| #![trigger a2.contains(z)] #![trigger b2.contains(z)]
                next_use(reqs, t, z) < reqs.len() implies (a2.contains(z) <==> b2.contains(z))
            by { lemma_next_use_step(reqs, u, z); }
        } else {
            let ya = choose|y: Page| #![trigger a.remove(y)]
                a.contains(y)
                && (forall|z: Page| a.contains(z) ==> next_use(reqs, u + 1, z) <= next_use(reqs, u + 1, y))
                && a2 == a.remove(y).insert(x);
            let yb = choose|y: Page| #![trigger b.remove(y)]
                b.contains(y)
                && (forall|z: Page| b.contains(z) ==> next_use(reqs, u + 1, z) <= next_use(reqs, u + 1, y))
                && b2 == b.remove(y).insert(x);
            assert forall|z: Page| #![trigger a2.contains(z)] #![trigger b2.contains(z)]
                next_use(reqs, t, z) < reqs.len() implies (a2.contains(z) <==> b2.contains(z))
            by {
                lemma_next_use_step(reqs, u, z);
                if z != x && a.contains(z) {
                    if z == ya {
                        lemma_belady_victims(reqs, u, a, b, ya, yb);
                    }
                    if z == yb {
                        assert(agree_live(reqs, u, b, a));
                        lemma_belady_victims(reqs, u, b, a, yb, ya);
                    }
                }
            }
        }
    } else {
        assert(s1[0] == s2[0]);
    }
}

proof fn lemma_belady_loads(reqs: Seq<Page>, k: nat, s1: Seq<Set<Page>>, s2: Seq<Set<Page>>, m: int)
    requires
        is_opt_schedule(s1, reqs, k),
        is_opt_schedule(s2, reqs, k),
        0 <= m <= reqs.len(),
    ensures loads_in(s1, 0, m) == loads_in(s2, 0, m),
    decreases m,
{
    if m > 0 {
        lemma_belady_loads(reqs, k, s1, s2, m - 1);
        lemma_belady_agree(reqs, k, s1, s2, m - 1);
        assert(next_use(reqs, m - 1, reqs[m - 1]) == m - 1);
        lemma_belady_load(reqs, k, s1, m - 1);
        lemma_belady_load(reqs, k, s2, m - 1);
    }
}

// ---- looping scans ----------------------------------------------------------------------

/// Requests less than a loop apart are different pages.
proof fn lemma_loop_distinct(reqs: Seq<Page>, n: nat, i: int, j: int)
    requires is_loop_scan(reqs, n), 0 <= i < j < reqs.len(), j - i < n,
    ensures reqs[i] != reqs[j],
    decreases i,
{
    if i >= n {
        assert(reqs[i] == reqs[i - n]);
        assert(reqs[j] == reqs[j - n]);
        lemma_loop_distinct(reqs, n, i - n, j - n);
    } else if j >= n {
        assert(reqs[j] == reqs[j - n]);
        assert(reqs[j - n] != reqs[i]);
    }
}

/// A page requested before `t` comes back within the next loop, if the sequence lasts that long.
proof fn lemma_loop_shift(reqs: Seq<Page>, n: nat, u: int, t: int) -> (j: int)
    requires is_loop_scan(reqs, n), 0 <= u < t, t + n <= reqs.len(),
    ensures t <= j < t + n, reqs[j] == reqs[u],
    decreases t - u,
{
    assert(reqs[u + n] == reqs[u + n - n]);
    if u + n >= t { u + n } else { lemma_loop_shift(reqs, n, u + n, t) }
}

/// On a loop, the page just requested (`reqs[t - 1]`) is next used no sooner than any other
/// page requested so far: it comes back only a whole loop later.
proof fn lemma_loop_victim(reqs: Seq<Page>, n: nat, t: int, z: Page)
    requires
        is_loop_scan(reqs, n),
        1 <= t < reqs.len(),
        reqs.subrange(0, t).to_set().contains(z),
        z != reqs[t],
    ensures next_use(reqs, t + 1, z) <= next_use(reqs, t + 1, reqs[t - 1]),
{
    let p = reqs[t - 1];
    let len = reqs.len() as int;
    lemma_next_use(reqs, t + 1, p);
    lemma_next_use(reqs, t + 1, z);
    if z != p {
        let np = next_use(reqs, t + 1, p);
        let bound = if t - 1 + n < len { t - 1 + n } else { len };
        if np < bound { lemma_loop_distinct(reqs, n, t - 1, np); }
        if t - 1 + n < len {
            let u = lemma_window_index(reqs, 0, t, z);
            let j = lemma_loop_shift(reqs, n, u, t);
            assert(reqs[t - 1 + n] == reqs[t - 1 + n - n]);
            if next_use(reqs, t + 1, z) > j { assert(reqs[j] != z); }
        }
    }
}

/// A file of `n` contiguous lines read in a loop is a looping scan.
proof fn lemma_file_scan_loop(base: Page, n: nat, len: nat)
    requires n >= 1, base + n <= Page::MAX + 1,
    ensures is_loop_scan(file_scan(base, n, len), n),
{
    let r = file_scan(base, n, len);
    assert forall|i: int, j: int| 0 <= i < j < n && j < r.len() implies r[i] != r[j] by {
        lemma_small_mod(i as nat, n);
        lemma_small_mod(j as nat, n);
    }
    assert forall|t: int| n <= t < r.len() implies #[trigger] r[t] == r[t - n] by {
        let m = n as int;
        lemma_fundamental_div_mod(t - m, m);
        lemma_mod_bound(t - m, m);
        let q = (t - m) / m;
        assert(t == (q + 1) * m + (t - m) % m) by (nonlinear_arith)
            requires t - m == m * q + (t - m) % m;
        lemma_fundamental_div_mod_converse(t, m, q + 1, (t - m) % m);
        lemma_mod_bound(t, m);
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

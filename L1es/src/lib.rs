// src/lib.rs
#![cfg_attr(verus_keep_ghost, feature(allocator_ext))] // needed by paging/memory Verus specs, as in main.rs
//
// Library target: the cache simulator core, shared by the `l1es` CLI and
// by external harnesses (fuzzers, model checkers, verifiers).

pub mod line;
pub mod memory;
pub mod set;
pub mod cache;
pub mod cache_config;
pub mod paging;
pub mod attacks;
// Kani-only fixed-size replacement for Vec, used by line/memory/set/cache.
#[cfg(kani)]
pub mod fixed_vec;

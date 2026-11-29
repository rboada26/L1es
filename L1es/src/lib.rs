// src/lib.rs
//
// Library target: the cache simulator core, shared by the `l1es` CLI and
// by external harnesses (fuzzers, model checkers, verifiers).

pub mod line;
pub mod memory;
pub mod set;
pub mod cache;
pub mod cache_config;
pub mod attacks;

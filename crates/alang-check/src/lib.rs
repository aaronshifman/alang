#![allow(clippy::result_large_err)]
//! Checking specs and laws: generating inputs from types, running properties in the
//! interpreter, shrinking failures, and caching results in the codebase.

pub mod adequacy;
mod deepen;
pub mod enumerate;
mod evidence;
pub mod generate;
mod harness;
mod merge;
pub mod mutate;
mod order;
#[doc(hidden)]
pub use order::callee_first;
mod precondition;
mod proofcache;
pub mod prove;
mod replay;
pub mod rng;
mod run;
pub mod shrink;
#[doc(hidden)]
pub mod smtval;
pub mod vacuity;
pub mod val;

pub use evidence::Evidence;
pub use generate::GENERATOR_VERSION;
pub use merge::{absorb, prefer_incoming};
pub use prove::{Proof, ProofStatus, ProveConfig};
pub use replay::{Replay, replay};
pub use run::{
    CheckConfig, CheckReport, CheckResult, Scope, Seed, Status, UncheckedCaller, Warning, cached,
    cached_all, check, check_report,
};
pub use val::Val;

// Proving runs mono and the encoder on `alang_smt::STACK`-sized threads and the interpreter on
// `RUN_STACK`-sized ones; alang-smt repeats the size, so the two must stay equal.
const _: () = assert!(alang_smt::STACK == alang_interp::RUN_STACK);

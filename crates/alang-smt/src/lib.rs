//! Proving properties with an external SMT solver (V5): the solver process, the fragment check
//! and monomorphisation, the SMT-LIB2 encoding, model decoding and query construction.

pub mod mono;
pub mod sexp;
pub mod solver;

pub use mono::{NotAttempted, Program};
pub use sexp::Sexp;
pub use solver::{Answer, Flavour, Query, Reply, Solver, SolverSpec};

/// Bump when the encoding changes meaning: every cached proof is then re-proved (spec §6).
pub const ENCODING_VERSION: u32 = 1;

/// The solver tests use (A21): `None` only for `ALANG_SMT=none`; panics if none resolves.
#[doc(hidden)]
pub fn test_solver() -> Option<SolverSpec> {
    match SolverSpec::resolve(None) {
        Ok(spec) => spec,
        Err(why) => panic!(
            "{why}: set ALANG_SMT to z3's path (mise which z3), or ALANG_SMT=none to skip solver tests"
        ),
    }
}

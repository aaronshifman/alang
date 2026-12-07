//! Proving properties with an external SMT solver (V5): the solver process, the fragment check
//! and monomorphisation, the SMT-LIB2 encoding, model decoding and query construction.

pub mod decode;
pub mod encode;
mod handlers;
pub mod mono;
pub mod query;
pub mod sexp;
pub mod solver;

pub use decode::SVal;
pub use mono::{NotAttempted, Program, SiteKind};
pub use sexp::Sexp;
pub use solver::{Answer, Flavour, Query, Reply, Solver, SolverSpec, Stop};

/// The stack size the recursive walks (`mono::property`, `mono::closed`) need for bodies nested to
/// the parser's limit (`alang_syntax::MAX_DEPTH`): run them on a thread this big. It is
/// `alang_interp::RUN_STACK` (256 MiB), the repo's convention for running code off the worker;
/// alang-smt does not depend on alang-interp, so the size is repeated here. Keep them equal.
pub const STACK: usize = 256 << 20;

/// Bump when the encoding changes meaning: every cached proof is then re-proved (spec §6).
///
/// 2: V5.1 (R8: a proof resting on a requires that never holds was stored as proved).
/// 3: V5.1 final (rows from intermediate V5.1 builds: untagged assumed rows, via props as
/// axioms, shared axiom lambdas).
pub const ENCODING_VERSION: u32 = 3;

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

/// Runs `f` on a scoped thread with a [`STACK`]-sized stack, as mono, the encoder and model
/// handling need, and returns its result. Being scoped, `f` may borrow from the caller (a
/// `Codebase` is `Send` but not `Sync`, so callers lend it as `&mut`). A panic in `f` is
/// resumed here, message intact.
pub fn on_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(s, f)
            .expect("a thread can be spawned")
            .join()
            .unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

/// A fake z3 that never answers a `check-sat` (A21): a shell script that answers the handshake
/// and the `@sync` markers, then sleeps on the first query until it is killed. Tests that halt
/// or time out an attempt use it so that they never depend on a real solver's speed. Checked in
/// (`tests/fixtures/slow-z3.sh`), so nothing is written to $TMPDIR; returns its absolute path,
/// for `ALANG_SMT` or a solver override.
#[doc(hidden)]
pub fn test_slow_solver() -> String {
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/slow-z3.sh").to_string()
}

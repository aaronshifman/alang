#![allow(clippy::result_large_err)]
//! Lowering: the stored hashed IR → Low IR (design doc, "Low IR" and "Passes").

mod builder;
mod collect;
mod ctors;
mod free;
mod ir;
mod lower;
mod matchc;
mod prims;
mod rc;
mod validate;

pub use collect::{Collected, Member, Source, collect};
pub use ctors::Ctors;
pub use ir::*;
pub use lower::lower;
pub use prims::PRIMS;

use alang_syntax::Diagnostic;

/// Why a program could not be lowered.
#[derive(Debug, Clone, PartialEq)]
pub enum LowerError {
    /// `quote` or `splice`, which only the build plan evaluates.
    Unsupported { what: &'static str, def: String },
    /// Loading a group from the codebase failed.
    Source(Diagnostic),
    /// A lowering invariant failed (a compiler bug, or corrupt input).
    Internal(String),
}

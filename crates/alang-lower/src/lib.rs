#![allow(clippy::result_large_err)]
//! Lowering: the stored hashed IR → Low IR (design doc, "Low IR" and "Passes").

mod builder;
mod collect;
mod ctors;
mod free;
mod ir;
mod lower;
mod matchc;
mod prelude;
mod prims;
mod quote;
mod rc;
mod scalars;
mod spec;
mod validate;

pub use collect::{Canonical, Collected, Member, Source, collect};
pub use ctors::Ctors;
pub use ir::*;
pub use lower::{EXTENSION_ENTRY, LowerOptions, lower, lower_collected, lower_extension};
pub use prelude::{PRELUDE_CTORS, PreludeCtor};
pub use prims::PRIMS;
pub use rc::{liveness, owned_at, owned_between};
pub use scalars::{Scalars, scalars};

use alang_syntax::Diagnostic;

/// Why a program could not be lowered.
#[derive(Debug, Clone, PartialEq)]
pub enum LowerError {
    /// A construct lowering cannot handle: a nested quotation, or an unexpanded `splice`.
    Unsupported { what: &'static str, def: String },
    /// A `quote` that would run in a native binary (outside any splice).
    QuoteAtRuntime { def: String },
    /// Loading a group from the codebase failed.
    Source(Diagnostic),
    /// A lowering invariant failed (a compiler bug, or corrupt input).
    Internal(String),
}

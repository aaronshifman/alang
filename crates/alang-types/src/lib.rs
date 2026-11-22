//! Type checking for alang: Hindley–Milner inference with let-polymorphism, algebraic data types,
//! and the built-in first-order constraint used by the structural built-ins.

// See alang-syntax: diagnostics are returned by value on purpose.
#![allow(clippy::result_large_err)]

mod print;
mod ty;
mod unify;

pub use print::{Namer, type_text};
pub use ty::{Scheme, SchemeVar, TvId, Tvs, Ty, letter_name, subst_gen};
pub use unify::{ConInfo, UnifyError};

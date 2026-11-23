#![allow(clippy::result_large_err)]
//! The native backend: Low IR → LLVM IR → a binary (design: Plan 6 spec, "6a design").

mod emit;

pub use emit::{FIRST_RESERVED_TAG, const_word, emit};

#![allow(clippy::result_large_err)]
//! Checking specs and laws: generating inputs from types, running properties in the
//! interpreter, shrinking failures, and caching results in the codebase.

pub mod generate;
pub mod rng;
pub mod shrink;
pub mod val;

pub use val::Val;

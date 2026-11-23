#![allow(clippy::result_large_err)]
//! The Low IR interpreter (design doc, "Interpreter").

mod budget;
mod heap;
pub mod structural;
mod value;

pub use budget::{Budget, Config, Fault};
pub use heap::{Heap, Obj};
pub use value::{Decoded, Word};

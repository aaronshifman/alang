#![allow(clippy::result_large_err)]
//! The Low IR interpreter (design doc, "Interpreter").

mod budget;
mod code;
mod eval;
mod heap;
mod machine;
pub mod structural;
mod value;

pub use budget::{Budget, Config, Fault};
pub use code::{CodeTerm, source, to_expr};
pub use eval::{EvalOutcome, Evaluated, eval};
pub use heap::{Heap, Obj};
pub use machine::{CapturedIo, Io, Outcome, ProcessIo, run};
pub use value::{Decoded, Word};

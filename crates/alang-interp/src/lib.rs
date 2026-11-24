#![allow(clippy::result_large_err)]
//! The Low IR interpreter (design doc, "Interpreter").

mod budget;
mod code;
mod conc;
mod eval;
mod expand;
mod heap;
mod machine;
pub mod os;
mod sched;
pub mod structural;
mod tasks;
mod unwind;
mod value;

pub use budget::{Budget, Config, Fault};
pub use code::{Code, CodeTerm, source, to_expr};
pub use eval::{EvalOutcome, Evaluated, eval, eval_with};
pub use expand::{Expansions, Phase, prepare, prepare_with_data};
pub use heap::{Chan, Heap, Obj};
pub use machine::{CapturedIo, Io, Outcome, ProcessIo, run, run_applied};
pub use value::{Decoded, Word};

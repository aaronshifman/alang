#![allow(clippy::result_large_err)]
//! The Low IR interpreter (design doc, "Interpreter").

mod budget;
mod canon;
mod code;
mod conc;
pub mod control;
pub mod debug;
mod eval;
mod expand;
mod heap;
mod locate;
mod machine;
pub mod net;
pub mod os;
pub mod sandbox;
mod sched;
mod state;
pub mod structural;
mod tasks;
mod unwind;
mod value;

pub use budget::{Budget, Config, Fault, FsPolicy, NetPolicy, Site, cancelled_fault};
pub use code::{Code, CodeTerm, source, to_expr};
pub use control::{Halt, Link, RUN_STACK, Slot, Slots};
pub use eval::{EvalOutcome, Evaluated, Failed, Prepared, eval, eval_with, prepare_eval};
pub use expand::{
    Expansions, Phase, expansion, prepare, prepare_extension, prepare_extension_in,
    prepare_with_data,
};
pub use heap::{Chan, Heap, Lost, Obj, Sock};
pub use locate::locate;
pub use machine::{CapturedIo, Inputs, Io, Outcome, ProcessIo, Shown, run, run_applied, run_shown};
pub use value::{Decoded, Word};

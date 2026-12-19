//! The machine: an explicit frame stack over Low IR. An alang call is a frame push, not a Rust
//! call; `tail-call` replaces the current frame.

use std::collections::{BTreeSet, HashMap};
use std::io::Write;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;

use alang_lower::{
    BlockId, CodeOp, CodeRef, Const, EffectId, FunId, GlobalId, Op, PreludeCtor, Prim, Program,
    Stmt, Term, Var,
};
use alang_store::{Hash, NO_NODE};
use alang_syntax::{Diagnostic, INT_MAX, INT_MIN, Lit};

use crate::budget::{Budget, Config, Fault, FsPolicy, NetPolicy, Site};
use crate::code::{Code, CodeTerm};
use crate::conc::not_sendable;
use crate::debug::IoOp;
use crate::heap::{Heap, Obj, Sock};
use crate::net::{self, NetErr};
use crate::os::{self, IoErr};
use crate::sandbox::{Access, Sandbox, Verdict};
use crate::structural;
use crate::tasks::{
    Clock, Connecting, Dir, Group, GroupId, Key, Rng, State, Task, TaskId, Then, Unwind, Wait,
    WithinId,
};
use crate::value::{Decoded, Word};

/// The 63 bits of an Int, as a two's-complement pattern.
const INT_BITS: u64 = (1 << 63) - 1;

/// A fault's trace keeps this many innermost sites ...
pub(crate) const TRACE_INNER: usize = 6;
/// ... and this many outermost ones.
pub(crate) const TRACE_OUTER: usize = 2;

/// Where a program's console IO goes. Files, environment and time are the same everywhere
/// (`crate::os`).
pub trait Io {
    fn print(&mut self, s: &str);
    fn eprint(&mut self, s: &str);
    /// The next line of input without its `\n`, or `None` at the end. `Err` holds the fault
    /// message for input that isn't UTF-8.
    fn read_line(&mut self) -> Result<Option<String>, String>;
    fn args(&self) -> Vec<String>;
    /// Whether `note` keeps what it is told (D2b B15): only then does the run build the
    /// `IoOp`s. False by default.
    fn logs(&self) -> bool {
        false
    }
    /// A file or network builtin completed (D2b B7): a debug session logs it, so a rewind
    /// past it can say the session diverged from the world. Called only when `logs` says so;
    /// nothing by default.
    fn note(&mut self, _op: IoOp) {}
}

/// IO for `eval`: output is captured (up to a limit), there are no arguments, and `read-line`
/// reads from `stdin`. Files are read and written on disk, environment variables and the working
/// directory are the process's, and `sleep` waits on the run's clock (virtual by default).
#[derive(Clone, Debug)]
pub struct CapturedIo {
    /// The output kept so far: at most `limit` bytes.
    pub stdout: String,
    /// What `eprint` wrote, kept the same way.
    pub stderr: String,
    /// Lines `read-line` returns, in order; then it returns `None`.
    pub stdin: std::collections::VecDeque<String>,
    limit: usize,
    /// The bytes printed past the limit and dropped.
    out_dropped: usize,
    /// The same for `stderr`.
    err_dropped: usize,
}

/// What follows captured output when `n` bytes of it were dropped past the limit.
pub(crate) fn truncation_marker(n: usize) -> String {
    format!("\n…[output truncated: {n} more bytes]")
}

/// Appends `s` to `buf`, keeping at most `limit` bytes; counts the rest in `dropped`.
fn capture(buf: &mut String, dropped: &mut usize, limit: usize, s: &str) {
    let room = limit.saturating_sub(buf.len());
    if s.len() <= room && *dropped == 0 {
        buf.push_str(s);
        return;
    }
    let mut keep = room.min(s.len());
    while !s.is_char_boundary(keep) {
        keep -= 1;
    }
    if *dropped > 0 {
        keep = 0;
    }
    buf.push_str(&s[..keep]);
    *dropped += s.len() - keep;
}

impl Default for CapturedIo {
    /// Keeps up to the default `Config::max_stdout`.
    fn default() -> Self {
        CapturedIo::with_limit(crate::budget::Config::default().max_stdout)
    }
}

impl CapturedIo {
    /// Keeps the first `limit` bytes of output, and counts the rest.
    pub fn with_limit(limit: usize) -> CapturedIo {
        CapturedIo {
            stdout: String::new(),
            stderr: String::new(),
            stdin: std::collections::VecDeque::new(),
            limit,
            out_dropped: 0,
            err_dropped: 0,
        }
    }

    /// The `eprint` output kept, followed by `\n…[output truncated: N more bytes]` if any was
    /// dropped. Leaves `stderr` empty.
    pub fn take_stderr(&mut self) -> String {
        let mut s = std::mem::take(&mut self.stderr);
        if self.err_dropped > 0 {
            s.push_str(&truncation_marker(self.err_dropped));
        }
        s
    }

    /// The bytes of output dropped past the limit.
    pub fn dropped_stdout(&self) -> usize {
        self.out_dropped
    }

    /// The `eprint` bytes dropped past the limit.
    pub fn dropped_stderr(&self) -> usize {
        self.err_dropped
    }

    /// The output kept, followed by `\n…[output truncated: N more bytes]` if any was dropped.
    pub fn into_text(self) -> String {
        let mut s = self.stdout;
        if self.out_dropped > 0 {
            s.push_str(&truncation_marker(self.out_dropped));
        }
        s
    }
}

impl Io for CapturedIo {
    fn print(&mut self, s: &str) {
        capture(&mut self.stdout, &mut self.out_dropped, self.limit, s);
    }

    fn eprint(&mut self, s: &str) {
        capture(&mut self.stderr, &mut self.err_dropped, self.limit, s);
    }

    fn read_line(&mut self) -> Result<Option<String>, String> {
        Ok(self.stdin.pop_front())
    }

    fn args(&self) -> Vec<String> {
        Vec::new()
    }
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[test]
    fn stderr_truncation_has_a_marker() {
        let mut io = CapturedIo::with_limit(4);
        io.eprint("ab");
        io.eprint("cdef");
        io.eprint("gh");
        assert_eq!(io.take_stderr(), "abcd\n…[output truncated: 4 more bytes]");
        assert_eq!(io.take_stderr(), "\n…[output truncated: 4 more bytes]");
        let mut io = CapturedIo::with_limit(4);
        io.eprint("ab");
        assert_eq!(io.take_stderr(), "ab");
    }
}

/// IO for running a program for real.
#[derive(Debug, Default)]
pub struct ProcessIo {
    pub args: Vec<String>,
}

impl Io for ProcessIo {
    fn print(&mut self, s: &str) {
        let mut out = std::io::stdout();
        let _ = out.write_all(s.as_bytes());
        let _ = out.flush();
    }

    fn eprint(&mut self, s: &str) {
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().write_all(s.as_bytes());
    }

    fn read_line(&mut self) -> Result<Option<String>, String> {
        use std::io::BufRead;
        let _ = std::io::stdout().flush();
        let mut buf = Vec::new();
        // On a read error, a non-empty partial line is returned as if it were complete (as
        // `runtime.c` does); an error with nothing read counts as the end of input.
        let r = std::io::stdin().lock().read_until(b'\n', &mut buf);
        match r {
            Ok(0) => Ok(None),
            Err(_) if buf.is_empty() => Ok(None),
            Ok(_) | Err(_) => {
                if buf.last() == Some(&b'\n') {
                    buf.pop();
                }
                String::from_utf8(buf)
                    .map(Some)
                    .map_err(|_| "stdin did not contain valid UTF-8".to_string())
            }
        }
    }

    fn args(&self) -> Vec<String> {
        self.args.clone()
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Outcome {
    Value(Word),
    Exited(i64),
}

/// Runs `prog`'s entry, drawing steps and time from `budget` (which may be shared with other
/// runs). Returns the outcome (or fault) and the heap its values live in.
pub fn run(
    prog: &Program,
    io: &mut dyn Io,
    config: &Config,
    budget: &mut Budget,
) -> (Result<Outcome, Fault>, Heap) {
    run_applied(prog, io, config, budget, &|_| Ok(Vec::new()))
}

/// Runs `prog`'s entry, then applies its value (a function) to the words `args` builds in the
/// heap (through `Inputs`, which can also call the program's applied functions), one argument
/// at a time, since functions are curried. Each argument is an owned reference, consumed by the
/// call as any `CallClosure` argument is. With no arguments this is `run`.
///
/// Supply at most the function's arity in arguments: applying a non-closure value gives an
/// `internal` fault. With fewer, the result is a partial-application closure, which the caller
/// owns. A builder that fails releases what it built first; its fault is blamed on `expr`
/// (or located inside the applied call it came from), and, unless it ends the run, everything
/// else is released too (`unwound`).
pub fn run_applied(
    prog: &Program,
    io: &mut dyn Io,
    config: &Config,
    budget: &mut Budget,
    args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
) -> (Result<Outcome, Fault>, Heap) {
    let mut m = Machine::new(prog, io, config, budget);
    let r = m.run_with(&mut NoHook, args);
    (r, m.heap)
}

/// What an argument builder (`run_applied`) gets (L1): the heap, and calls of the program's
/// applied functions (generate-via), run to their end in the entry task.
pub struct Inputs<'m, 'p, 'io, 'b> {
    m: &'m mut Machine<'p, 'io, 'b>,
}

impl Inputs<'_, '_, '_, '_> {
    pub fn heap(&mut self) -> &mut Heap {
        &mut self.m.heap
    }

    /// Applies `fun` (a `Program.applied` function) to `arg` (owned); the result is owned. A
    /// fault inside is located there, and its frames are released. The builder returns it,
    /// after releasing what it built: the run then ends with it, everything else released.
    pub fn apply(&mut self, fun: FunId, arg: Word) -> Result<Word, Fault> {
        self.m.call_nested(fun, arg)
    }
}

/// How a shown run ended (`run_shown`).
#[derive(Debug, Clone, PartialEq)]
pub enum Shown {
    /// The entry's value, shown.
    Value(String),
    Exited(i64),
}

/// `run`, with the entry's value shown (cut at `max_bytes`) inside the machine, before the
/// globals are released: a canonical function `show` runs may read a global (L1 A7).
pub fn run_shown(
    prog: &Program,
    io: &mut dyn Io,
    config: &Config,
    budget: &mut Budget,
    max_bytes: Option<usize>,
) -> (Result<Shown, Fault>, Heap) {
    let (r, heap, _) = run_shown_noted(prog, io, config, budget, max_bytes);
    (r, heap)
}

/// `run_shown`, with the run's notes (a `net.not_allowed` refusal, N4 plan A20).
pub(crate) fn run_shown_noted(
    prog: &Program,
    io: &mut dyn Io,
    config: &Config,
    budget: &mut Budget,
    max_bytes: Option<usize>,
) -> (Result<Shown, Fault>, Heap, Vec<Diagnostic>) {
    let mut m = Machine::new(prog, io, config, budget);
    let r = m.run_shown_with(&mut NoHook, &|_| Ok(Vec::new()), max_bytes);
    let notes = m.notes();
    (r, m.heap, notes)
}

/// Whether `finish_run` shows the entry's value, and cut at how many bytes.
#[derive(Clone, Copy)]
enum Show {
    No,
    Cut(Option<usize>),
}

/// Where a run is between its entry and its end (D2b B3): machine state, so a run saved
/// mid-`drive` can continue from it (`continue_shown_with`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RunPhase {
    /// The entry's own frames run; the arguments are not built yet.
    Entry,
    /// Applying the arguments: `next` is the index of the next one to apply, of `n`. Argument
    /// `next - 1` is the one being applied, from just before its call.
    Applying { next: usize, n: usize },
}

/// How `finish_run` ended: an outcome, or (asked to show it) the value shown.
enum Ended {
    Outcome(Outcome),
    Shown(String),
}

/// What a debugger sees of a run. Every method is called only when `ACTIVE`, so the ordinary
/// instance (`NoHook`) costs nothing.
pub(crate) trait Hook {
    const ACTIVE: bool;
    /// Before each step. `m.at_instruction()` says whether the step will run the current
    /// task's top frame's next statement or terminator. An `Err` ends the run with it.
    fn before(&mut self, m: &mut Machine) -> Result<(), Fault>;
    /// After each step that did not end the run.
    fn after(&mut self, m: &mut Machine) -> Result<(), Fault>;
    /// A fault, located, before it unwinds anything. An `Err` ends the run with it. It is
    /// first-chance: it fires for every task-local fault, a catch-fault may catch it later
    /// (N7a; `Machine::fault_would_be_caught` says whether one will).
    fn fault(&mut self, m: &mut Machine, f: &Fault) -> Result<(), Fault>;
    /// Before argument `i` of `n` is applied (`run_applied`).
    fn applying(&mut self, _m: &mut Machine, _i: usize, _n: usize) {}
    /// Frames of the current task moved by the step just taken (V7 H32): after the step,
    /// before `after`.
    fn moved(&mut self, _m: &Machine, _ev: Moved) {}
}

/// Frames a `perform`, a resume or a drop moved (V7 H32, spec §4.2's pops and pushes), by
/// serial, bottom first. Recorded only for a hook (`Machine.track_moves`).
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Moved {
    /// A `perform` detached these frames into a continuation.
    Detached(Vec<u64>),
    /// A resume attached them again; or, `dropping`, a drop attached them to unwind them.
    Attached { serials: Vec<u64>, dropping: bool },
}

/// The hook of an ordinary run: nothing.
pub(crate) struct NoHook;

impl Hook for NoHook {
    const ACTIVE: bool = false;
    fn before(&mut self, _: &mut Machine) -> Result<(), Fault> {
        Ok(())
    }
    fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
        Ok(())
    }
    fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(crate) enum GState {
    Uninit,
    /// The initializing task, and the id the next spawned task would get when it started.
    Running(TaskId, TaskId),
    Done(Word),
}

#[derive(Clone, Copy)]
pub(crate) enum Ret {
    /// The entry: its value is the outcome.
    Root,
    /// Into this variable of the caller.
    Var(Var),
    /// A CAF's initializer: cache the value, and also put it in the caller's variable.
    Global(GlobalId, Var),
    /// The first frame of a spawned task: its value ends the task.
    Task,
    /// A `scope` body: its value goes to the group, then into this variable of the caller.
    Scope(GroupId, Var),
    /// A `with-mutex` callback: its `Pair` updates this mutex; the second component goes into
    /// the caller's variable.
    Mutex(Word, Var),
    /// The bottom frame of a handled body: handler record `Machine.handles[k]` (V7 H28).
    Handle(u32),
    /// A structural walk's canonical call (`Machine::call_nested`, L1 A6).
    Nested,
    /// A `catch-fault` thunk (N7a): its value goes into this variable of the caller as
    /// `(Ok v)`; a task-local fault unwinding to it goes there as `(Err (Pair code message))`.
    Catch(Var),
    /// A `within` thunk (N7a): its value goes into this variable of the caller as `(Some v)`;
    /// the unwind its expiry starts (`Unwind::Expire` of this id) ends here with `(None)`.
    Within(Var, WithinId),
}

/// A `handle`'s handler, from `Op::Handle` until its body returns or unwinds (V7 H28, H29).
/// `Clone` copies owned `Word`s without `inc`: clone only as part of a whole-machine save
/// (D2b B4).
#[derive(Clone)]
pub(crate) struct HandleRec {
    pub(crate) effect: EffectId,
    /// Owned: the clause closures (operation order), and the return clause.
    pub(crate) clauses: Vec<Word>,
    pub(crate) ret_clause: Option<Word>,
    /// Where the handle's value goes: the frame that ran `handle`, then whoever resumed the body
    /// last. `None` while the body is suspended in a continuation (or being dropped).
    pub(crate) ret: Option<Ret>,
}

/// A continuation's slot: `Machine.conts`, indexed by `Obj::Cont(id)` (V7 H28). `Clone` copies
/// owned `Word`s without `inc`: clone only as part of a whole-machine save (D2b B4).
#[derive(Clone)]
pub(crate) enum ContSlot {
    /// The detached segment, bottom (the `Ret::Handle` frame) first; the top frame waits for
    /// the operation's result in `dst`. `owner` is the task that captured it (H29).
    Suspended {
        frames: Vec<Frame>,
        dst: Var,
        owner: TaskId,
    },
    /// Resumed once already, or dropped or abandoned (H29): any further resume faults.
    Resumed,
}

/// Where a call of a function value runs, when the value is a continuation: a resume is a drop
/// point (H29) unless the caller has just passed one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DropAt {
    /// Inside the top frame's statement (its pc is past it): a drop rewinds the pc.
    Stmt,
    /// Inside the top frame's terminator: a drop leaves the pc as it is.
    Term,
    /// Not a drop point.
    Not,
}

/// A call's activation: where it is, its locals, and where its value goes. `Clone` copies
/// owned `Word`s without `inc`: clone only as part of a whole-machine save (D2b B4).
#[derive(Clone)]
pub(crate) struct Frame {
    pub(crate) fun: FunId,
    pub(crate) block: BlockId,
    pub(crate) pc: usize,
    pub(crate) locals: Vec<Word>,
    pub(crate) ret: Ret,
    /// Unique among the run's frames: a debugger tells a tail call's new frame from the old.
    pub(crate) serial: u64,
}

#[cfg(test)]
mod state_tests {
    use super::*;

    /// What a snapshot copies is `Send` and `Clone` (D2b B4): the front end keeps it, and a fork
    /// runs it on another thread.
    #[test]
    fn machine_state_types_are_send_and_clone() {
        fn send_clone<T: Send + Clone>() {}
        send_clone::<crate::heap::Obj>();
        send_clone::<Frame>();
        send_clone::<crate::tasks::Group>();
        send_clone::<crate::tasks::DropMark>();
        send_clone::<HandleRec>();
        send_clone::<ContSlot>();
        send_clone::<crate::machine::CapturedIo>();
        // A snapshot taken before a replay's inputs are applied keeps their builder (B3).
        send_clone::<crate::debug::Args>();
        send_clone::<crate::state::MachineState>();
    }
}

/// What one step asks of the run loop.
pub(crate) enum Step {
    /// Keep running the current task.
    Go,
    /// A yield point: the scheduler chooses who runs next.
    Yield,
    /// Park the current task.
    Park(Wait),
    /// The entry returned this value.
    Finished(Word),
    /// The current task finished; it was not the entry.
    TaskDone,
    Exit(i64),
    /// The entry unwound with this fault.
    Failed(Fault),
    /// A nested call's frame returned this value (`Machine::call_nested`).
    NestedDone(Word),
    /// A nested call's frame unwound; the task's `unwinding` holds the fault.
    NestedUnwound,
}

pub(crate) enum PrimResult {
    Value(Word),
    /// The value of a yield-point primitive.
    Yield(Word),
    Park(Wait),
    Exit(i64),
}

/// What a run refuses, checked before every primitive (`Machine::check_guard`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Guard {
    /// `debug_eval`'s sub-run (A15): effects fault, and so do st writes to objects in slots
    /// below this watermark (those that existed before the sub-run).
    Pure(usize),
    /// A splice expanding (C5 plan, A6): io faults with `splice.io`; async is allowed.
    Splice,
    /// A debug session with watches (D2a B8): writes to watched objects are noted
    /// (`Machine::note_write`). Nothing is refused.
    Watch,
}

/// The objects a debug session watches (D2a B6, B7), and the write to one just noted. Plain
/// data, but its words are references. A snapshot (B10) that shares the live heap must `inc`
/// each pinned object and a pending write's held old value; one that copies the heap
/// (copy-on-write, D2b §3) copies their reference counts with it, so a plain clone is right.
/// Two watches on one object give one stop per write, labelled with the first added
/// (`Noted::id`).
#[derive(Debug, Default, Clone)]
pub(crate) struct Watches {
    pub(crate) list: Vec<Watched>,
    /// Noted before the write runs, taken by the hook's `after` (or released by its `fault`
    /// when the write faulted, or by the next write `note_write` notes).
    pub(crate) pending: Option<Noted>,
}

/// A watched Ref or Array: the session holds one reference to it (the pin), so its slot is
/// never another object's.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Watched {
    pub(crate) id: u32,
    pub(crate) obj: Word,
    /// For an element watch, the element's index.
    pub(crate) index: Option<usize>,
}

/// A write to a watched object, noted before it runs.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Noted {
    /// The first watch it hits.
    pub(crate) id: u32,
    pub(crate) obj: Word,
    /// The element written (`None` for a Ref); for a push, the index it creates.
    pub(crate) index: Option<usize>,
    /// The value before the write, held (one reference) until the hook has compared it;
    /// `None` for a push.
    pub(crate) old: Option<Word>,
}

pub(crate) struct Machine<'p, 'io, 'b> {
    pub(crate) prog: &'p Program,
    pub(crate) heap: Heap,
    pub(crate) globals: Vec<GState>,
    pub(crate) frames: Vec<Frame>,
    pub(crate) budget: &'b mut Budget,
    pub(crate) max_alloc: usize,
    /// The most words the heap may hold (approximately; see `Heap::words`).
    pub(crate) max_heap_words: usize,
    pub(crate) max_depth: usize,
    pub(crate) io: &'io mut dyn Io,
    /// The next binder id `CodeOp::Fresh` hands out.
    pub(crate) next_id: i64,
    pub(crate) tasks: Vec<Task>,
    /// The running task. Its frames are `frames`; `tasks[cur].frames` is empty meanwhile.
    pub(crate) cur: TaskId,
    pub(crate) runnable: Vec<TaskId>,
    /// `(deadline, task)`, earliest first; entries that don't match the task's `timer` are stale.
    pub(crate) timers: BTreeSet<(u64, TaskId)>,
    /// Late timers: `timeout` deadlines, which fire only when no task is runnable (C2 plan, R10).
    pub(crate) deadlines: BTreeSet<(u64, TaskId)>,
    pub(crate) rng: Rng,
    pub(crate) clock: Clock,
    pub(crate) groups: Vec<Group>,
    /// The tasks parked on each key, for `wake`. Entries may be stale.
    pub(crate) waiters: HashMap<Key, Vec<TaskId>>,
    /// Tasks not done, counting the entry.
    pub(crate) live: usize,
    pub(crate) max_tasks: usize,
    /// The most sockets open at once (N4 plan A19).
    pub(crate) max_sockets: usize,
    /// Which hosts the network builtins may reach (N4 plan A20).
    pub(crate) net: NetPolicy,
    /// The run's first network refusal (A20): the builtin and the host it was given.
    pub(crate) net_refused: Option<(&'static str, String)>,
    /// Which paths the file builtins may use (F1 spec §4).
    pub(crate) fs: FsPolicy,
    /// The run's first file refusal (F1 spec §7): the builtin, the path it was given, and why.
    pub(crate) fs_refused: Option<(&'static str, String, Verdict)>,
    /// The file or network builtin running was refused by the run's policy: it did nothing,
    /// so `noted` does not log it (D2b B7). Cleared by `noted`.
    pub(crate) refused: bool,
    /// The run's io keeps notes (`Io::logs`): file and network builtins tell it when they
    /// complete (D2b B7). Read once, when the machine is made.
    pub(crate) logs: bool,
    /// Set when env-var returns `(Some _)` (F1 spec §6).
    pub(crate) env_read: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// The socket keys some task has parked on and that no wake has cleared yet, in order
    /// (N4 plan A18). Entries may be stale; `schedule` drops them as it meets them.
    pub(crate) sock_keys: BTreeSet<Key>,
    /// The tasks parked on a name resolution (`Key::Resolve`), in order. Entries may be stale.
    pub(crate) resolve_waits: BTreeSet<TaskId>,
    /// `Config.resolve_delay_ms`.
    pub(crate) resolve_delay_ms: u64,
    /// The running resolver threads counted against `max_resolvers`, and that cap
    /// (`Machine::resolve`).
    pub(crate) resolvers: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    pub(crate) max_resolvers: usize,
    /// When `schedule` last polled the sockets without waiting (it does so at most once per
    /// millisecond).
    pub(crate) last_net_poll: Option<std::time::Instant>,
    /// `alang_lower::liveness` of each function unwinding has met, for `owned_at`.
    pub(crate) liveness: HashMap<FunId, Rc<Vec<BTreeSet<Var>>>>,
    /// The serial the next frame gets.
    pub(crate) next_serial: u64,
    /// The primitives this run refuses (`check_guard`), or notes (`note_write`). `None` in
    /// ordinary runs.
    pub(crate) guard: Option<Guard>,
    /// A debug session's watches; empty, and never read, unless `guard` is `Guard::Watch`.
    pub(crate) watches: Watches,
    /// Handler records, by `Ret::Handle` index; `None` is free (V7 H28).
    pub(crate) handles: Vec<Option<HandleRec>>,
    pub(crate) free_handles: Vec<u32>,
    /// Continuations, by `Obj::Cont` id (V7 H28).
    pub(crate) conts: Vec<ContSlot>,
    /// Slots of continuations whose object is freed and that are resumed or dropped.
    pub(crate) free_conts: Vec<u32>,
    /// Record `moves` for a hook (`run_with`, when `H::ACTIVE`).
    pub(crate) track_moves: bool,
    pub(crate) moves: Vec<Moved>,
    /// The entry's value (or the fault it unwound with) while it waits for orphaned tasks
    /// (`Wait::Orphans`).
    pub(crate) result: Option<Result<Word, Fault>>,
    /// How many canonical calls run one inside another (`call_nested`, L1 A6).
    pub(crate) canon_depth: u32,
    /// The `within`s whose frames are live (running, or in a suspended continuation), by id
    /// (N7a): the task they belong to and their deadline (`None`: already expired).
    pub(crate) withins: HashMap<WithinId, (TaskId, Option<u64>)>,
    /// `(deadline, id)` of the `within`s still to expire, earliest first. Late timers, as
    /// `timeout`'s: on the virtual clock they fire only when no task is runnable (R10).
    pub(crate) within_deadlines: BTreeSet<(u64, WithinId)>,
    /// The id the next `within` gets.
    pub(crate) next_within: WithinId,
    /// Where the run is: the entry, or applying its arguments (D2b B3).
    pub(crate) phase: RunPhase,
    /// The arguments not applied yet, in order (owned references; D2b B3). Released when the
    /// run ends before applying them, as a call would have.
    pub(crate) pending_args: Vec<Word>,
}

fn out_of_memory(what: &str, n: usize, max: usize) -> Fault {
    Fault::new(
        "eval.out_of_memory",
        format!("{what} of {n} is larger than the limit of {max}"),
    )
}

pub(crate) fn heap_full(words: usize, max: usize) -> Fault {
    Fault::new(
        "eval.out_of_memory",
        format!("the heap would hold about {words} words, more than the limit of {max}"),
    )
}

fn index(len: usize, i: i64) -> Result<usize, Fault> {
    usize::try_from(i).ok().filter(|i| *i < len).ok_or_else(|| {
        Fault::new(
            "eval.index_out_of_bounds",
            format!("index {i} is out of bounds for length {len}"),
        )
    })
}

impl<'p, 'io, 'b> Machine<'p, 'io, 'b> {
    pub(crate) fn new(
        prog: &'p Program,
        io: &'io mut dyn Io,
        config: &Config,
        budget: &'b mut Budget,
    ) -> Machine<'p, 'io, 'b> {
        let logs = io.logs();
        Machine {
            prog,
            heap: if config.no_reuse {
                Heap::with_no_reuse()
            } else {
                Heap::new()
            },
            globals: vec![GState::Uninit; prog.globals.len()],
            frames: Vec::new(),
            budget,
            max_alloc: config.max_alloc,
            max_heap_words: config.max_heap_words,
            max_depth: config.max_depth,
            io,
            next_id: 1,
            tasks: Vec::new(),
            cur: 0,
            runnable: Vec::new(),
            timers: BTreeSet::new(),
            deadlines: BTreeSet::new(),
            rng: Rng::new(config.seed),
            clock: Clock::new(config.real_clock),
            groups: Vec::new(),
            waiters: HashMap::new(),
            live: 0,
            max_tasks: config.max_tasks,
            max_sockets: config.max_sockets,
            net: config.net,
            net_refused: None,
            fs: config.fs.clone(),
            fs_refused: None,
            refused: false,
            logs,
            env_read: config.env_read.clone(),
            sock_keys: BTreeSet::new(),
            resolve_waits: BTreeSet::new(),
            resolve_delay_ms: config.resolve_delay_ms,
            // With the test hook, the run counts its own resolvers: the process-wide count is
            // shared by tests running in parallel, so a small cap on it wouldn't be
            // deterministic. Abandoned threads still count, as they do process-wide.
            resolvers: match config.max_resolvers {
                Some(_) => Default::default(),
                None => LIVE_RESOLVERS.clone(),
            },
            max_resolvers: config.max_resolvers.unwrap_or(MAX_RESOLVERS),
            last_net_poll: None,
            liveness: HashMap::new(),
            next_serial: 0,
            guard: config.splice.then_some(Guard::Splice),
            watches: Watches::default(),
            handles: Vec::new(),
            free_handles: Vec::new(),
            conts: Vec::new(),
            free_conts: Vec::new(),
            track_moves: false,
            moves: Vec::new(),
            result: None,
            canon_depth: 0,
            withins: HashMap::new(),
            within_deadlines: BTreeSet::new(),
            next_within: 0,
            phase: RunPhase::Entry,
            pending_args: Vec::new(),
        }
    }

    /// Runs the entry, then applies its value to `args` (see `run_applied`), reporting to `h`.
    pub(crate) fn run_with<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
    ) -> Result<Outcome, Fault> {
        self.track_moves = H::ACTIVE;
        match self.run(h, args, Show::No)? {
            Ended::Outcome(o) => Ok(o),
            Ended::Shown(_) => Err(Fault::internal("a run showed a value it was not asked to")),
        }
    }

    /// `run_with`, the entry's value shown (cut at `max_bytes`) before the globals are
    /// released (`run_shown`).
    pub(crate) fn run_shown_with<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        max_bytes: Option<usize>,
    ) -> Result<Shown, Fault> {
        self.track_moves = H::ACTIVE;
        shown(self.run(h, args, Show::Cut(max_bytes))?)
    }

    /// Continues a run restored from a snapshot (D2b B2): from the top of `drive`, in the phase
    /// it was saved in, then as `run_shown_with`.
    pub(crate) fn continue_shown_with<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        max_bytes: Option<usize>,
    ) -> Result<Shown, Fault> {
        self.track_moves = H::ACTIVE;
        let ended = self
            .finish_run(h, args, Show::Cut(max_bytes))
            .map_err(|f| self.located(f))?;
        shown(ended)
    }
}

/// A shown run's end (`run_shown_with`, `continue_shown_with`).
fn shown(ended: Ended) -> Result<Shown, Fault> {
    match ended {
        Ended::Shown(s) => Ok(Shown::Value(s)),
        Ended::Outcome(Outcome::Exited(n)) => Ok(Shown::Exited(n)),
        Ended::Outcome(Outcome::Value(_)) => Err(Fault::internal(
            "a shown run ended without showing its value",
        )),
    }
}

impl<'p> Machine<'p, '_, '_> {
    fn run<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        show: Show,
    ) -> Result<Ended, Fault> {
        self.run_unlocated(h, args, show)
            .map_err(|f| self.located(f))
    }

    /// Starts a run: the entry task and frame, then `finish_run`.
    fn run_unlocated<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        show: Show,
    ) -> Result<Ended, Fault> {
        // The entry task; applied arguments run in it too.
        self.tasks.push(Task::new("expr".into()));
        self.live = 1;
        self.phase = RunPhase::Entry;
        // A halt requested before the run cancels it before the first step.
        if let Err(f) = self.budget.halted() {
            return Err(self.report(h, f));
        }
        if let Err(f) = self.push(self.prog.entry, &[], Ret::Root) {
            return Err(self.report(h, f));
        }
        self.finish_run(h, args, show)
    }

    /// The rest of a run, from the top of `drive` in the run's phase (D2b B2, B3): the entry's
    /// frames, then each argument applied in turn, then the end. A run restored mid-`drive`
    /// continues here. With `Show::Cut`, the entry's value is shown before the globals are
    /// released.
    fn finish_run<H: Hook>(
        &mut self,
        h: &mut H,
        args: &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        show: Show,
    ) -> Result<Ended, Fault> {
        let mut r = self.drive(h);
        if self.phase == RunPhase::Entry {
            let v = match r? {
                Outcome::Value(w) => w,
                o => return Ok(Ended::Outcome(o)),
            };
            let built = match args(&mut Inputs { m: self }) {
                Ok(a) => a,
                Err(f) => {
                    let mut f = self.report(h, f);
                    if f.ends_run() {
                        return Err(f);
                    }
                    // The builder released what it built (an applied call unwound its own
                    // frames): release the entry's value and the rest, as `drive` does for a
                    // fault that unwound the entry.
                    let rest = self
                        .heap
                        .dec(v)
                        .and_then(|()| self.release_globals())
                        .and_then(|()| self.abandon_conts());
                    if let Err(g) = rest {
                        return Err(self.report(h, g));
                    }
                    f.unwound = true;
                    return Err(f);
                }
            };
            self.phase = RunPhase::Applying {
                next: 0,
                n: built.len(),
            };
            self.pending_args = built;
            r = Ok(Outcome::Value(v));
        }
        let v = loop {
            let v = match r {
                Ok(Outcome::Value(w)) => w,
                // The arguments not applied yet are released, as a call would have.
                r => {
                    for b in std::mem::take(&mut self.pending_args) {
                        if let Err(f) = self.heap.dec(b) {
                            return Err(self.report(h, f));
                        }
                    }
                    return r.map(Ended::Outcome);
                }
            };
            // Unreachable: the `Entry` block above sets `Applying`.
            let RunPhase::Applying { next, n } = self.phase else {
                return Err(self.report(h, Fault::internal("a run applied in its entry phase")));
            };
            debug_assert_eq!(n, next + self.pending_args.len());
            if self.pending_args.is_empty() {
                break v;
            }
            let a = self.pending_args.remove(0);
            self.phase = RunPhase::Applying { next: next + 1, n };
            if H::ACTIVE {
                h.applying(self, next, n);
            }
            r = match self.call_value(v, a, Ret::Root, DropAt::Not) {
                Ok(()) => self.drive(h),
                Err(f) => Err(self.report(h, f)),
            };
        };
        // Shown while the globals are still there: a canonical function may read one (A7).
        let shown = match show {
            Show::No => None,
            Show::Cut(max) => {
                let s = self.show_value(v, max);
                let freed = self.heap.dec(v);
                match s.and_then(|s| freed.map(|()| s)) {
                    Ok(s) => Some(s),
                    Err(f) => {
                        let mut f = self.report(h, f);
                        if f.ends_run() {
                            return Err(f);
                        }
                        // The fault unwound its canonical call: release the rest, as `drive`
                        // does for a fault that unwound the entry.
                        if let Err(g) = self.release_globals().and_then(|()| self.abandon_conts()) {
                            return Err(self.report(h, g));
                        }
                        f.unwound = true;
                        return Err(f);
                    }
                }
            }
        };
        // A normal end: release the globals, then settle every continuation still suspended
        // (H30), so the heap holds only what the result holds.
        if let Err(f) = self.release_globals().and_then(|()| self.abandon_conts()) {
            return Err(self.report(h, f));
        }
        Ok(match shown {
            Some(s) => Ended::Shown(s),
            None => Ended::Outcome(Outcome::Value(v)),
        })
    }

    /// `f` located and shown to `h`, as it leaves the run (or `h`'s own fault, if it ends the
    /// run differently). Off the per-step path.
    #[cold]
    fn report<H: Hook>(&mut self, h: &mut H, f: Fault) -> Fault {
        let f = self.located(f);
        if H::ACTIVE
            && let Err(g) = h.fault(self, &f)
        {
            return g;
        }
        f
    }

    /// Steps, switching tasks at yield points, until the root frame returns or the program
    /// exits. A task-local fault unwinds its task (C2 plan, R8); one that unwinds the entry
    /// ends the run, after the globals are released, with `unwound` set. Every fault is shown
    /// to `h` once, when it is raised.
    fn drive<H: Hook>(&mut self, h: &mut H) -> Result<Outcome, Fault> {
        loop {
            if H::ACTIVE {
                h.before(self)?;
            }
            let step = match self.step() {
                Ok(s) => s,
                Err(f) => {
                    let f = self.located(f);
                    if H::ACTIVE {
                        self.deliver_moves(h);
                        h.fault(self, &f)?;
                    }
                    if f.ends_run() {
                        return Err(f);
                    }
                    self.begin_unwind(Unwind::Fault(f));
                    Step::Go
                }
            };
            if H::ACTIVE {
                self.deliver_moves(h);
            }
            let scheduled = match step {
                Step::Go => Ok(()),
                Step::Yield => {
                    self.ready(self.cur);
                    self.schedule()
                }
                Step::Park(w) => {
                    self.park(w);
                    self.schedule()
                }
                Step::TaskDone => self.schedule(),
                Step::NestedDone(_) | Step::NestedUnwound => {
                    let f = Fault::internal("a nested call ended outside its caller");
                    return Err(self.report(h, f));
                }
                Step::Exit(n) => return Ok(Outcome::Exited(n)),
                Step::Finished(w) => {
                    debug_assert_eq!(self.cur, 0, "only the entry task returns to the root");
                    return Ok(Outcome::Value(w));
                }
                // The hook saw this fault when it was raised.
                Step::Failed(mut f) => {
                    if let Err(g) = self.release_globals().and_then(|()| self.abandon_conts()) {
                        return Err(self.report(h, g));
                    }
                    f.unwound = true;
                    return Err(f);
                }
            };
            if let Err(f) = scheduled {
                return Err(self.report(h, f));
            }
            if H::ACTIVE {
                h.after(self)?;
            }
            if self.heap.words() > self.max_heap_words {
                let f = heap_full(self.heap.words(), self.max_heap_words);
                return Err(self.report(h, f));
            }
        }
    }

    /// Hands the frames moved by the last step to `h` (H32).
    fn deliver_moves<H: Hook>(&mut self, h: &mut H) {
        for ev in std::mem::take(&mut self.moves) {
            h.moved(self, ev);
        }
    }

    /// Whether the next step runs the current task's top frame's next statement or terminator
    /// (not a resumption, not an unwinding step).
    pub(crate) fn at_instruction(&self) -> bool {
        let t = self.task();
        t.resume.is_none() && t.unwinding.is_none() && !self.frames.is_empty()
    }

    pub(crate) fn release_globals(&mut self) -> Result<(), Fault> {
        for g in std::mem::take(&mut self.globals) {
            if let GState::Done(w) = g {
                self.heap.dec(w)?;
            }
        }
        Ok(())
    }

    /// The definition to blame for a fault in a task with these frames: the innermost frame
    /// whose function belongs to a definition, or `expr`. Returns (origin, function, def).
    pub(crate) fn blame(&self, frames: &[Frame]) -> (Option<(Hash, u32)>, String, String) {
        let funs = &self.prog.funs;
        if let Some(fr) = frames
            .iter()
            .rev()
            .find(|fr| funs[fr.fun as usize].origin.is_some())
        {
            let fun = &funs[fr.fun as usize];
            return (fun.origin, fun.name.clone(), fun.def.clone());
        }
        let fun = frames
            .last()
            .map(|fr| funs[fr.fun as usize].name.clone())
            .unwrap_or_default();
        (None, fun, "expr".into())
    }

    /// `f`, blamed on the current task's frames unless it already names a definition (a fault
    /// re-raised from another task keeps its own, and its task).
    pub(crate) fn located(&self, mut f: Fault) -> Fault {
        if f.def.is_empty() {
            let (origin, fun, def) = self.blame(&self.frames);
            f.origin = origin;
            f.fun = fun;
            f.def = def;
            (f.trace, f.elided) = self.trace(&self.frames);
            if f.task.is_none() && self.cur != 0 {
                f.task = Some(self.task().site.clone());
                f.task_id = Some(self.cur);
            }
        }
        f
    }

    /// The source sites of `frames`, innermost first, skipping frames without a node (curry
    /// wrappers); at most 6 innermost and 2 outermost, with the count left out.
    pub(crate) fn trace(&self, frames: &[Frame]) -> (Vec<Site>, usize) {
        let sites = frames.iter().rev().filter_map(|fr| {
            let fun = &self.prog.funs[fr.fun as usize];
            let node = fun.origin_before(fr.block, fr.pc);
            (node != NO_NODE && (fun.origin.is_some() || fun.def == "expr")).then_some(Site {
                member: fun.origin,
                node,
            })
        });
        // Collected lazily into a fixed window: a stack overflow has a million frames.
        let mut inner = Vec::with_capacity(TRACE_INNER + TRACE_OUTER);
        let mut outer = [None; TRACE_OUTER];
        let mut n = 0usize;
        for s in sites {
            if inner.len() < TRACE_INNER {
                inner.push(s);
            } else {
                outer[(n - TRACE_INNER) % TRACE_OUTER] = Some(s);
            }
            n += 1;
        }
        let kept = n.saturating_sub(TRACE_INNER).min(TRACE_OUTER);
        // Site `k` past the innermost ones went to slot `k % TRACE_OUTER`; the last `kept` of
        // them, innermost first.
        let past = n.saturating_sub(TRACE_INNER);
        for k in past - kept..past {
            inner.extend(outer[k % TRACE_OUTER]);
        }
        let elided = n - inner.len();
        (inner, elided)
    }

    /// A new frame running `fun` on `args`.
    pub(crate) fn new_frame(&mut self, fun: FunId, args: &[Word], ret: Ret) -> Frame {
        let f = &self.prog.funs[fun as usize];
        let mut locals = vec![Word::UNIT; f.vars as usize];
        for (p, a) in f.params.iter().zip(args) {
            locals[*p as usize] = *a;
        }
        self.next_serial += 1;
        Frame {
            fun,
            block: 0,
            pc: 0,
            locals,
            ret,
            serial: self.next_serial,
        }
    }

    /// Pushes a frame running `fun` on `args`, which it consumes: if the stack is full, they
    /// are released.
    pub(crate) fn push(&mut self, fun: FunId, args: &[Word], ret: Ret) -> Result<(), Fault> {
        if self.frames.len() >= self.max_depth {
            for a in args {
                self.heap.dec(*a)?;
            }
            return Err(Fault::new(
                "eval.stack_overflow",
                format!("the call stack is deeper than {} frames", self.max_depth),
            ));
        }
        let fr = self.new_frame(fun, args, ret);
        self.frames.push(fr);
        Ok(())
    }

    pub(crate) fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("a frame is running")
    }

    fn get(&self, v: Var) -> Word {
        self.frames.last().expect("a frame is running").locals[v as usize]
    }

    fn gets(&self, vs: &[Var]) -> Vec<Word> {
        vs.iter().map(|v| self.get(*v)).collect()
    }

    pub(crate) fn set(&mut self, v: Var, w: Word) {
        self.frame().locals[v as usize] = w;
    }

    pub(crate) fn step(&mut self) -> Result<Step, Fault> {
        self.budget.charge()?;
        if let Some(w) = self.task_mut().resume.take() {
            return self.resume(w);
        }
        if self.task().unwinding.is_some() {
            return self.unwind_step();
        }
        let prog: &'p Program = self.prog;
        let (fun, block, pc) = {
            let fr = self.frame();
            (fr.fun, fr.block, fr.pc)
        };
        let b = &prog.funs[fun as usize].blocks[block as usize];
        if pc < b.stmts.len() {
            self.frame().pc += 1;
            return match &b.stmts[pc] {
                Stmt::Let(dst, op) => self.op(*dst, op),
                Stmt::Inc(v) => {
                    let w = self.get(*v);
                    self.heap.inc(w)?;
                    Ok(Step::Go)
                }
                Stmt::Dec(v) => {
                    let w = self.get(*v);
                    self.heap.dec(w)?;
                    Ok(Step::Go)
                }
            };
        }
        self.term(&b.term)
    }

    fn op(&mut self, dst: Var, op: &'p Op) -> Result<Step, Fault> {
        if let (Some(guard), Op::Prim { prim, args, .. }) = (self.guard, op) {
            match guard {
                Guard::Watch => self.note_write(*prim, args)?,
                g => self.check_guard(*prim, args, g)?,
            }
        }
        let v = match op {
            Op::Const(c) => self.constant(c),
            Op::Alloc { ctor, fields } => {
                let fields = self.gets(fields);
                self.heap.alloc(Obj::Ctor { tag: *ctor, fields })
            }
            Op::Field { obj, index } => {
                let w = match self.heap.get(self.get(*obj)) {
                    Some(
                        Obj::Ctor { fields, .. }
                        | Obj::Closure {
                            captured: fields, ..
                        },
                    ) => *fields
                        .get(*index as usize)
                        .ok_or_else(|| Fault::internal("a field out of range"))?,
                    _ => return Err(Fault::internal("a field of a value without fields")),
                };
                // The result is owned.
                self.heap.inc(w)?;
                w
            }
            Op::Call { fun, args } => {
                let args = self.gets(args);
                self.push(*fun, &args, Ret::Var(dst))?;
                return Ok(Step::Go);
            }
            Op::CallClosure { clo, arg } => {
                let (c, a) = (self.get(*clo), self.get(*arg));
                // A closure first: a continuation goes through `call_value`.
                if let Some(Obj::Closure { fun, .. }) = self.heap.get(c) {
                    let fun = *fun;
                    self.push(fun, &[c, a], Ret::Var(dst))?;
                } else {
                    self.call_value(c, a, Ret::Var(dst), DropAt::Stmt)?;
                }
                return Ok(Step::Go);
            }
            Op::MakeClosure { fun, captured } => {
                let captured = self.gets(captured);
                self.heap.alloc(Obj::Closure {
                    fun: *fun,
                    captured,
                })
            }
            Op::Global(g) => match self.globals[*g as usize] {
                GState::Done(w) => {
                    self.check_global_reader(*g, w)?;
                    self.heap.inc(w)?;
                    w
                }
                GState::Running(owner, _) if owner == self.cur => {
                    return Err(Fault::new(
                        "eval.cyclic_init",
                        format!(
                            "`{}` needs its own value while computing it",
                            self.prog.globals[*g as usize].name
                        ),
                    ));
                }
                GState::Running(owner, first) => {
                    if self.spawned_while(owner, first, self.cur) {
                        return Err(Fault::new(
                            "global.cyclic_init",
                            format!(
                                "`{}` is needed by a task started while computing it",
                                self.prog.globals[*g as usize].name
                            ),
                        ));
                    }
                    // Waiting for another task's initializer is a yield point.
                    if let Some(s) = self.yield_point()? {
                        return Ok(s);
                    }
                    return Ok(Step::Park(Wait::Retry(Key::Global(*g), "a global's value")));
                }
                GState::Uninit => {
                    // Push first: if the push fails, the global stays `Uninit`.
                    self.push(
                        self.prog.globals[*g as usize].init,
                        &[],
                        Ret::Global(*g, dst),
                    )?;
                    self.globals[*g as usize] =
                        GState::Running(self.cur, self.tasks.len() as TaskId);
                    return Ok(Step::Go);
                }
            },
            Op::Code { op, args } => self.code(op, &self.gets(args))?,
            Op::Handle {
                effect,
                body,
                clauses,
                ret,
            } => {
                if self.drop_point(DropAt::Stmt)? {
                    return Ok(Step::Go);
                }
                let rec = HandleRec {
                    effect: *effect,
                    clauses: self.gets(clauses),
                    ret_clause: ret.map(|r| self.get(r)),
                    ret: Some(Ret::Var(dst)),
                };
                let body = self.get(*body);
                return self.handle(rec, body);
            }
            Op::Perform {
                effect,
                index,
                args,
            } => {
                if self.drop_point(DropAt::Stmt)? {
                    return Ok(Step::Go);
                }
                let args = self.gets(args);
                return self.perform(dst, *effect, *index, args);
            }
            Op::Prim {
                prim: Prim::Scope,
                args,
                ..
            } => {
                if let Some(s) = self.yield_point()? {
                    return Ok(s);
                }
                let f = self.get(args[0]);
                return self.scope(dst, f);
            }
            Op::Prim {
                prim: Prim::Timeout,
                args,
                ..
            } => {
                if let Some(s) = self.yield_point()? {
                    return Ok(s);
                }
                let (ms, f) = (self.int(self.get(args[0]))?, self.get(args[1]));
                return self.timeout(dst, ms, f);
            }
            Op::Prim {
                prim: Prim::Race,
                args,
                ..
            } => {
                if let Some(s) = self.yield_point()? {
                    return Ok(s);
                }
                let (f, g) = (self.get(args[0]), self.get(args[1]));
                return self.race(dst, f, g);
            }
            Op::Prim {
                prim: Prim::WithMutex,
                args,
                ..
            } => {
                if let Some(s) = self.yield_point()? {
                    return Ok(s);
                }
                let (f, m) = (self.get(args[0]), self.get(args[1]));
                return self.with_mutex(dst, m, f);
            }
            Op::Prim {
                prim: Prim::CatchFault,
                args,
                ..
            } => {
                // Not a yield point, but the thunk may be a continuation: a drop point first.
                if self.drop_point(DropAt::Stmt)? {
                    return Ok(Step::Go);
                }
                let f = self.get(args[0]);
                return self.catch_fault(dst, f);
            }
            Op::Prim {
                prim: Prim::Within,
                args,
                ..
            } => {
                if let Some(s) = self.yield_point()? {
                    return Ok(s);
                }
                let (ms, f) = (self.int(self.get(args[0]))?, self.get(args[1]));
                return self.within(dst, ms, f);
            }
            Op::Prim { prim, args, .. } => {
                if prim.yields()
                    && let Some(s) = self.yield_point()?
                {
                    return Ok(s);
                }
                let args = self.gets(args);
                match self.prim(*prim, &args)? {
                    PrimResult::Value(w) => w,
                    PrimResult::Yield(w) => {
                        self.set(dst, w);
                        return Ok(Step::Yield);
                    }
                    PrimResult::Park(w) => return Ok(Step::Park(w)),
                    PrimResult::Exit(n) => return Ok(Step::Exit(n)),
                }
            }
        };
        self.set(dst, v);
        Ok(Step::Go)
    }

    /// Refuses `prim` under `guard`. In a pure sub-run (A15): io and async primitives always,
    /// st writes to an object in a slot below the watermark. In a splice: io primitives.
    #[cold]
    fn check_guard(&self, prim: Prim, args: &[Var], guard: Guard) -> Result<(), Fault> {
        use Prim::*;
        let old = match guard {
            Guard::Pure(old) => old,
            Guard::Splice if prim.is_io() => {
                return Err(Fault::new(
                    "splice.io",
                    format!("a splice may not perform io: it called `{}`", prim.name()),
                ));
            }
            Guard::Splice | Guard::Watch => return Ok(()),
        };
        let refused = match prim {
            ArraySet => Heap::slot(self.get(args[2]))
                .is_some_and(|i| i < old)
                .then_some("writes to state made outside the expression"),
            ArrayPush | RefSet => Heap::slot(self.get(args[1]))
                .is_some_and(|i| i < old)
                .then_some("writes to state made outside the expression"),
            _ => always_impure(prim),
        };
        match refused {
            Some(why) => Err(Fault::new(
                "debug.eval_effect",
                format!(
                    "`{}` {why}; debug_eval only runs pure expressions",
                    prim.name()
                ),
            )),
            None => Ok(()),
        }
    }

    /// Under `Guard::Watch`: notes a write `prim` is about to make to a watched object (D2a
    /// B7), keeping the value it overwrites alive (one reference) for the hook to compare.
    /// `array-set!`, `array-push!` and `ref-set!` are the only primitives that write a Ref or
    /// an Array (as in `check_guard`). A set out of range notes nothing (it faults). Other
    /// primitives leave a pending write alone; a new noted write releases it first. So writes
    /// inside canonical functions (`call_nested` runs without hooks) coalesce: the outer step's
    /// `after` sees only the last one, with that write's old value, whatever the function
    /// computes after it. (The typer gives canonical functions no effects, so this guards the
    /// machine rather than a program alang accepts.)
    #[cold]
    fn note_write(&mut self, prim: Prim, args: &[Var]) -> Result<(), Fault> {
        let (obj, at) = match prim {
            Prim::RefSet => (self.get(args[1]), None),
            Prim::ArraySet => (self.get(args[2]), Some(self.get(args[0]))),
            Prim::ArrayPush => (self.get(args[1]), None),
            _ => return Ok(()),
        };
        let Some(slot) = Heap::slot(obj) else {
            return Ok(());
        };
        let (index, old) = match (self.heap.get(obj), prim) {
            (Some(Obj::Ref(x)), _) => (None, Some(*x)),
            (Some(Obj::Array(xs)), Prim::ArrayPush) => (Some(xs.len()), None),
            (Some(Obj::Array(xs)), _) => {
                let Some(k) = at
                    .and_then(|i| match i.decode() {
                        Decoded::Int(i) => usize::try_from(i).ok(),
                        _ => None,
                    })
                    .filter(|&k| k < xs.len())
                else {
                    return Ok(());
                };
                (Some(k), Some(xs[k]))
            }
            _ => return Ok(()),
        };
        let Some(w) =
            self.watches.list.iter().find(|w| {
                Heap::slot(w.obj) == Some(slot) && (w.index.is_none() || w.index == index)
            })
        else {
            return Ok(());
        };
        if let Some(o) = old {
            self.heap.inc(o)?;
        }
        // An earlier write still pending: one inside a canonical function, or one whose
        // primitive faulted and was caught.
        if let Some(Noted { old: Some(w), .. }) = self.watches.pending.take() {
            self.heap.dec(w)?;
        }
        self.watches.pending = Some(Noted {
            id: w.id,
            obj,
            index,
            old,
        });
        Ok(())
    }

    fn term(&mut self, t: &'p Term) -> Result<Step, Fault> {
        match t {
            Term::Ret(x) => {
                let v = self.get(*x);
                self.ret(v)
            }
            Term::TailCall { fun, args } => {
                let args = self.gets(args);
                let ret = self.frames.pop().expect("a frame is running").ret;
                self.push(*fun, &args, ret)?;
                Ok(Step::Go)
            }
            Term::TailCallClosure { clo, arg } => {
                let (c, a) = (self.get(*clo), self.get(*arg));
                let f = match self.heap.get(c) {
                    Some(Obj::Closure { fun, .. }) => *fun,
                    Some(Obj::Cont(_)) => {
                        // The checks run before the frame is popped (H28).
                        self.resume_cont(c, a, None, DropAt::Term)?;
                        return Ok(Step::Go);
                    }
                    _ => return Err(Fault::internal("calling a non-closure")),
                };
                let ret = self.frames.pop().expect("a frame is running").ret;
                self.push(f, &[c, a], ret)?;
                Ok(Step::Go)
            }
            Term::SwitchTag {
                scrut,
                arms,
                default,
            } => {
                let w = self.get(*scrut);
                let tag = match w.decode() {
                    Decoded::Ctor(id) => id,
                    _ => match self.heap.get(w) {
                        Some(Obj::Ctor { tag, .. }) => *tag,
                        _ => return Err(Fault::internal("switch-tag on a non-constructor")),
                    },
                };
                let target = arms
                    .iter()
                    .find(|a| a.0 == tag)
                    .map(|a| a.1)
                    .or(*default)
                    .ok_or_else(|| Fault::internal("no branch for a constructor"))?;
                self.goto(target, &[]);
                Ok(Step::Go)
            }
            Term::SwitchInt {
                scrut,
                arms,
                default,
            } => {
                let n = match self.get(*scrut).decode() {
                    Decoded::Int(n) => n,
                    Decoded::Char(c) => c as i64,
                    Decoded::Bool(b) => b as i64,
                    _ => return Err(Fault::internal("switch-int on a non-integer")),
                };
                let target = arms.iter().find(|a| a.0 == n).map_or(*default, |a| a.1);
                self.goto(target, &[]);
                Ok(Step::Go)
            }
            Term::Jump { target, args } => {
                let args = self.gets(args);
                self.goto(*target, &args);
                Ok(Step::Go)
            }
            Term::Unreachable => Err(Fault::internal(
                "reached code the type checker proved unreachable",
            )),
        }
    }

    fn goto(&mut self, b: BlockId, args: &[Word]) {
        let prog = self.prog;
        let fr = self.frame();
        let params = &prog.funs[fr.fun as usize].blocks[b as usize].params;
        for (p, a) in params.iter().zip(args) {
            fr.locals[*p as usize] = *a;
        }
        fr.block = b;
        fr.pc = 0;
    }

    fn ret(&mut self, v: Word) -> Result<Step, Fault> {
        let fr = self.frames.pop().expect("a frame is running");
        // The common case, without `deliver`'s dispatch.
        if let Ret::Var(d) = fr.ret {
            self.set(d, v);
            return Ok(Step::Go);
        }
        self.deliver(&fr, fr.ret, v)
    }

    /// Delivers `v`, the value of frame `fr` (popped), to `ret`.
    fn deliver(&mut self, fr: &Frame, ret: Ret, v: Word) -> Result<Step, Fault> {
        match ret {
            // The entry's end: drops first, then (once no task is left) the outcome.
            Ret::Root => self.task_end(true, Ok(v)),
            Ret::Var(d) => {
                self.set(d, v);
                Ok(Step::Go)
            }
            Ret::Global(g, d) => {
                // The global keeps `v`'s reference; the caller's variable gets a new one.
                self.globals[g as usize] = GState::Done(v);
                self.wake(Key::Global(g));
                // Before `inc`: on a fault the global holds the only reference.
                self.check_global_reader(g, v)?;
                self.heap.inc(v)?;
                self.set(d, v);
                Ok(Step::Go)
            }
            Ret::Task => {
                if self.heap.mutable_reachable(v) {
                    // Released before the task's end, so a continuation it held drops in this
                    // task (H29).
                    self.heap.dec(v)?;
                    let mut f = not_sendable("a task's result");
                    let (origin, fun, def) = self.blame(std::slice::from_ref(fr));
                    (f.origin, f.fun, f.def) = (origin, fun, def);
                    (f.trace, f.elided) = self.trace(std::slice::from_ref(fr));
                    f.task = Some(self.task().site.clone());
                    f.task_id = Some(self.cur);
                    return self.task_end(false, Err(f));
                }
                self.task_end(false, Ok(v))
            }
            Ret::Scope(g, d) => {
                let grp = &mut self.groups[g as usize];
                grp.pending = Some(v);
                grp.dst = d;
                // A drop point (H29) before the wait: a continuation the body dropped may hold a
                // mutex one of the scope's tasks needs (natively, it stays held until the drop).
                if self.start_drop(Then::Scope(g))? {
                    return Ok(Step::Go);
                }
                self.group_wait(g)
            }
            Ret::Mutex(m, d) => self.mutex_return(m, d, v),
            Ret::Nested => Ok(Step::NestedDone(v)),
            Ret::Catch(d) => {
                let w = self.pctor(PreludeCtor::Ok, vec![v]);
                self.set(d, w);
                Ok(Step::Go)
            }
            Ret::Within(d, id) => {
                self.end_within(id);
                let w = self.option(Some(v));
                self.set(d, w);
                Ok(Step::Go)
            }
            // The handled body returned: the handler is gone, and the return clause (or the
            // identity) gives the handle's value.
            Ret::Handle(k) => {
                let (ret_clause, to) = self.free_handle(k)?;
                let to =
                    to.ok_or_else(|| Fault::internal("a running handled body has no return"))?;
                match ret_clause {
                    Some(c) => {
                        self.call_value(c, v, to, DropAt::Not)?;
                        Ok(Step::Go)
                    }
                    None => self.deliver(fr, to, v),
                }
            }
        }
    }

    pub(crate) fn closure_fun(&self, c: Word) -> Result<FunId, Fault> {
        match self.heap.get(c) {
            Some(Obj::Closure { fun, .. }) => Ok(*fun),
            _ => Err(Fault::internal("calling a non-closure")),
        }
    }

    fn constant(&mut self, c: &Const) -> Word {
        match c {
            Const::Int(n) => Word::int(*n),
            Const::Char(c) => Word::char(*c),
            Const::Bool(b) => Word::bool(*b),
            Const::Unit => Word::UNIT,
            Const::Ctor(id) => Word::ctor(*id),
            Const::Str(s) => self.heap.alloc(Obj::Str(s.clone())),
            Const::Float(x) => self.heap.alloc(Obj::Float(*x)),
            Const::Bytes(b) => self.heap.alloc(Obj::Bytes(b.clone())),
        }
    }

    fn int(&self, w: Word) -> Result<i64, Fault> {
        match w.decode() {
            Decoded::Int(n) => Ok(n),
            _ => Err(Fault::internal("expected an Int")),
        }
    }

    fn bool(&self, w: Word) -> Result<bool, Fault> {
        match w.decode() {
            Decoded::Bool(b) => Ok(b),
            _ => Err(Fault::internal("expected a Bool")),
        }
    }

    /// Executes a code-building operation. Arguments are borrowed; the result is owned.
    fn code(&mut self, op: &CodeOp, a: &[Word]) -> Result<Word, Fault> {
        let t = match op {
            CodeOp::Fresh => {
                let id = self.next_id;
                self.next_id += 1;
                return Ok(Word::int(id));
            }
            CodeOp::Var => CodeTerm::Var(self.int(a[0])?),
            CodeOp::Lit => CodeTerm::Lit(self.lit(a[0])?),
            CodeOp::Ref(k) => {
                self.code_ref(*k, false)?;
                CodeTerm::Ref(*k)
            }
            CodeOp::Builtin(n) => CodeTerm::Builtin(n.clone()),
            CodeOp::Ctor(k) => {
                self.ctor_ref(*k, a.len())?;
                CodeTerm::Ctor(*k, self.codes(a)?)
            }
            CodeOp::App => CodeTerm::App(self.code_of(a[0])?, self.code_of(a[1])?),
            CodeOp::Lam => CodeTerm::Lam(self.int(a[0])?, self.code_of(a[1])?),
            CodeOp::Let => CodeTerm::Let(self.int(a[0])?, self.code_of(a[1])?, self.code_of(a[2])?),
            CodeOp::If => CodeTerm::If(
                self.code_of(a[0])?,
                self.code_of(a[1])?,
                self.code_of(a[2])?,
            ),
            CodeOp::Match => {
                let arms = a[1..]
                    .chunks(2)
                    .map(|pb| Ok((self.code_of(pb[0])?, self.code_of(pb[1])?)))
                    .collect::<Result<_, Fault>>()?;
                CodeTerm::Match(self.code_of(a[0])?, arms)
            }
            CodeOp::PWild => CodeTerm::PWild,
            CodeOp::PBind => CodeTerm::PBind(self.int(a[0])?),
            CodeOp::PLit => CodeTerm::PLit(self.lit(a[0])?),
            CodeOp::PCtor(k) => {
                self.ctor_ref(*k, a.len())?;
                CodeTerm::PCtor(*k, self.codes(a)?)
            }
        };
        Ok(self.heap.alloc(Obj::Code(Arc::new(Code::new(t)?))))
    }

    fn code_of(&self, w: Word) -> Result<Arc<Code>, Fault> {
        match self.heap.get(w) {
            Some(Obj::Code(t)) => Ok(t.clone()),
            _ => Err(Fault::internal("expected a Code value")),
        }
    }

    fn codes(&self, ws: &[Word]) -> Result<Vec<Arc<Code>>, Fault> {
        ws.iter().map(|w| self.code_of(*w)).collect()
    }

    /// A literal value as syntax.
    fn lit(&self, w: Word) -> Result<Lit, Fault> {
        Ok(match w.decode() {
            Decoded::Int(n) => Lit::Int(n),
            Decoded::Char(c) => Lit::Char(c),
            Decoded::Bool(b) => Lit::Bool(b),
            Decoded::Unit => Lit::Unit,
            Decoded::Ptr(_) => match self.heap.get(w) {
                Some(Obj::Str(s)) => Lit::Str(s.clone()),
                Some(Obj::Float(x)) => Lit::Float(*x),
                Some(Obj::Bytes(b)) => Lit::Bytes(b.clone()),
                _ => return Err(Fault::internal("a literal that is not a literal value")),
            },
            Decoded::Ctor(_) => {
                return Err(Fault::internal("a literal that is not a literal value"));
            }
        })
    }

    /// The code reference `k`, which must name a constructor if `ctor`, or a term otherwise.
    fn code_ref(&self, k: u32, ctor: bool) -> Result<&'p CodeRef, Fault> {
        let prog: &'p Program = self.prog;
        match prog.code_refs.get(k as usize) {
            Some(r) if matches!(r, CodeRef::Ctor { .. }) == ctor => Ok(r),
            _ => Err(Fault::internal(format!("a bad code reference {k}"))),
        }
    }

    /// Checks that constructor reference `k` takes `n` arguments.
    fn ctor_ref(&self, k: u32, n: usize) -> Result<(), Fault> {
        let CodeRef::Ctor { ty, index, .. } = self.code_ref(k, true)? else {
            unreachable!("code_ref checked the kind")
        };
        let arity = self
            .prog
            .ctors
            .iter()
            .filter(|c| c.ty == *ty)
            .nth(*index as usize)
            .map(|c| c.arity as usize);
        match arity {
            Some(a) if a == n => Ok(()),
            _ => Err(Fault::internal(format!(
                "quoted constructor {k} applied to {n} codes"
            ))),
        }
    }

    fn char(&self, w: Word) -> Result<char, Fault> {
        match w.decode() {
            Decoded::Char(c) => Ok(c),
            _ => Err(Fault::internal("expected a Char")),
        }
    }

    fn float(&self, w: Word) -> Result<f64, Fault> {
        match self.heap.get(w) {
            Some(Obj::Float(x)) => Ok(*x),
            _ => Err(Fault::internal("expected a Float")),
        }
    }

    fn str(&self, w: Word) -> Result<&str, Fault> {
        match self.heap.get(w) {
            Some(Obj::Str(s)) => Ok(s),
            _ => Err(Fault::internal("expected a String")),
        }
    }

    fn bytes(&self, w: Word) -> Result<&[u8], Fault> {
        match self.heap.get(w) {
            Some(Obj::Bytes(bs)) => Ok(bs),
            _ => Err(Fault::internal("expected Bytes")),
        }
    }

    fn array(&self, w: Word) -> Result<&Vec<Word>, Fault> {
        match self.heap.get(w) {
            Some(Obj::Array(xs)) => Ok(xs),
            _ => Err(Fault::internal("expected an Array")),
        }
    }

    fn array_mut(&mut self, w: Word) -> Result<&mut Vec<Word>, Fault> {
        match self.heap.get_mut(w) {
            Some(Obj::Array(xs)) => Ok(xs),
            _ => Err(Fault::internal("expected an Array")),
        }
    }

    /// Fails with `eval.out_of_memory` if `words` more would take the heap past its limit, so
    /// that a large string or array is refused before it is made.
    fn reserve(&self, words: usize) -> Result<(), Fault> {
        let total = self.heap.words().saturating_add(words);
        if total > self.max_heap_words {
            return Err(heap_full(total, self.max_heap_words));
        }
        Ok(())
    }

    /// A prelude constructor applied to owned `fields`.
    pub(crate) fn pctor(&mut self, c: PreludeCtor, fields: Vec<Word>) -> Word {
        let tag = *self
            .prog
            .prelude
            .get(c as usize)
            .expect("the program has no prelude table (a hand-built test program?)");
        if fields.is_empty() {
            Word::ctor(tag)
        } else {
            self.heap.alloc(Obj::Ctor { tag, fields })
        }
    }

    fn io_error(&mut self, e: IoErr) -> Word {
        let c = match e {
            IoErr::NotFound => PreludeCtor::NotFound,
            IoErr::PermissionDenied => PreludeCtor::PermissionDenied,
            IoErr::AlreadyExists => PreludeCtor::AlreadyExists,
            IoErr::IsDirectory => PreludeCtor::IsDirectory,
            IoErr::Other(m) => {
                let s = self.string(m);
                return self.pctor(PreludeCtor::Other, vec![s]);
            }
        };
        self.pctor(c, vec![])
    }

    /// `(Ok w)` or `(Err e)`; takes ownership of `w`.
    fn io_result(&mut self, r: Result<Word, IoErr>) -> Word {
        match r {
            Ok(w) => self.pctor(PreludeCtor::Ok, vec![w]),
            Err(e) => {
                let e = self.io_error(e);
                self.pctor(PreludeCtor::Err, vec![e])
            }
        }
    }

    /// `(Some w)` or `(None)`; takes ownership of `w`.
    pub(crate) fn option(&mut self, v: Option<Word>) -> Word {
        match v {
            Some(w) => self.pctor(PreludeCtor::Some, vec![w]),
            None => self.pctor(PreludeCtor::None, vec![]),
        }
    }

    pub(crate) fn string(&mut self, s: String) -> Word {
        self.heap.alloc(Obj::Str(s))
    }

    fn float_word(&mut self, x: f64) -> Word {
        self.heap.alloc(Obj::Float(x))
    }

    fn prim(&mut self, p: Prim, a: &[Word]) -> Result<PrimResult, Fault> {
        use Prim::*;
        // Set only inside a builtin `noted` wraps, which clears it.
        debug_assert!(!self.refused);
        let v = match p {
            Add | Sub | Mul | Div | Rem | Lt | Le | Gt | Ge => {
                let (x, y) = (self.int(a[0])?, self.int(a[1])?);
                match p {
                    Add => Word::int(x.wrapping_add(y)),
                    Sub => Word::int(x.wrapping_sub(y)),
                    Mul => Word::int(x.wrapping_mul(y)),
                    Div | Rem if y == 0 => {
                        return Err(Fault::new("eval.div_by_zero", "division by zero"));
                    }
                    // On 63-bit values, `wrapping_div` can't overflow i64; the result wraps when encoded.
                    Div => Word::int(x.wrapping_div(y)),
                    Rem => Word::int(x.wrapping_rem(y)),
                    Lt => Word::bool(x < y),
                    Le => Word::bool(x <= y),
                    Gt => Word::bool(x > y),
                    _ => Word::bool(x >= y),
                }
            }
            BitAnd | BitOr | BitXor => {
                let (x, y) = (self.int(a[0])?, self.int(a[1])?);
                Word::int(match p {
                    BitAnd => x & y,
                    BitOr => x | y,
                    _ => x ^ y,
                })
            }
            BitNot => Word::int(!self.int(a[0])?),
            BitCount => Word::int(((self.int(a[0])? as u64) & INT_BITS).count_ones() as i64),
            ShiftLeft | ShiftRight | ShiftRightLogical => {
                let (k, x) = (self.int(a[0])?, self.int(a[1])?);
                if !(0..=62).contains(&k) {
                    return Err(Fault::new(
                        "int.bad_shift",
                        format!("shift amount {k} is outside 0..=62"),
                    ));
                }
                let k = k as u32;
                Word::int(match p {
                    // The encoding drops bit 63, so this wraps within 63 bits like `*`.
                    ShiftLeft => x.wrapping_shl(k),
                    ShiftRight => x >> k,
                    _ => (((x as u64) & INT_BITS) >> k) as i64,
                })
            }
            FAdd | FSub | FMul | FDiv | FLt | FLe | FGt | FGe => {
                let (x, y) = (self.float(a[0])?, self.float(a[1])?);
                match p {
                    FAdd => self.float_word(x + y),
                    FSub => self.float_word(x - y),
                    FMul => self.float_word(x * y),
                    FDiv => self.float_word(x / y),
                    FLt => Word::bool(x < y),
                    FLe => Word::bool(x <= y),
                    FGt => Word::bool(x > y),
                    _ => Word::bool(x >= y),
                }
            }
            IntToFloat => {
                let n = self.int(a[0])?;
                self.float_word(n as f64)
            }
            FloatToInt => {
                let x = self.float(a[0])?;
                // `as` saturates and maps NaN to 0; clamp to the 63-bit range in integers, since
                // `INT_MAX as f64` rounds up to 2^62.
                Word::int((x.trunc() as i64).clamp(INT_MIN, INT_MAX))
            }
            Sqrt | Floor | Ceil | Round | Trunc | Exp | Log | Log2 | Log10 | Sin | Cos | Tan
            | Asin | Acos | Atan => {
                let x = self.float(a[0])?;
                let r = match p {
                    Sqrt => x.sqrt(),
                    Floor => x.floor(),
                    Ceil => x.ceil(),
                    Round => x.round(), // half away from zero, as C `round`
                    Trunc => x.trunc(),
                    Exp => x.exp(),
                    Log => x.ln(),
                    Log2 => x.log2(),
                    Log10 => x.log10(),
                    Sin => x.sin(),
                    Cos => x.cos(),
                    Tan => x.tan(),
                    Asin => x.asin(),
                    Acos => x.acos(),
                    _ => x.atan(),
                };
                self.float_word(r)
            }
            Powf | Atan2 => {
                let (x, y) = (self.float(a[0])?, self.float(a[1])?);
                self.float_word(if p == Powf { x.powf(y) } else { x.atan2(y) })
            }
            IsNan | IsInfinite | IsFinite => {
                let x = self.float(a[0])?;
                Word::bool(match p {
                    IsNan => x.is_nan(),
                    IsInfinite => x.is_infinite(),
                    _ => x.is_finite(),
                })
            }
            StringToFloat => {
                let x = alang_syntax::parse_float_text(self.str(a[0])?);
                let w = x.map(|x| self.float_word(x));
                self.option(w)
            }
            Not => Word::bool(!self.bool(a[0])?),
            // Through canonical functions (L1 A6); the raw arms below are the fast path.
            Eq if !self.prog.canon.is_empty() => Word::bool(
                structural::compare_in(self, a[0], a[1], "eq")? == std::cmp::Ordering::Equal,
            ),
            Compare if !self.prog.canon.is_empty() => {
                Word::int(match structural::compare_in(self, a[0], a[1], "compare")? {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => 1,
                })
            }
            Hash if !self.prog.canon.is_empty() => Word::int(structural::hash_in(self, a[0])?),
            Show if !self.prog.canon.is_empty() => {
                let s = structural::show_in(self, a[0], None)?;
                self.string(s)
            }
            Eq => Word::bool(structural::eq(
                &self.heap,
                self.prog,
                a[0],
                a[1],
                self.budget,
            )?),
            Compare => Word::int(
                match structural::compare(&self.heap, self.prog, a[0], a[1], self.budget)? {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => 1,
                },
            ),
            Hash => Word::int(structural::hash(&self.heap, self.prog, a[0], self.budget)?),
            Show => {
                let s = structural::show(&self.heap, self.prog, a[0], self.budget)?;
                self.string(s)
            }
            StringAppend => {
                let (x, y) = (self.str(a[0])?, self.str(a[1])?);
                let n = x.len().saturating_add(y.len());
                if n > self.max_alloc {
                    return Err(out_of_memory("a string", n, self.max_alloc));
                }
                self.reserve(n.div_ceil(8))?;
                let s = format!("{x}{y}");
                self.string(s)
            }
            StringLength => Word::int(self.str(a[0])?.len() as i64),
            StringCharAt => {
                let i = self.int(a[0])?;
                let s = self.str(a[1])?;
                let c = usize::try_from(i)
                    .ok()
                    .filter(|i| s.is_char_boundary(*i))
                    .and_then(|i| s[i..].chars().next())
                    .ok_or_else(|| {
                        Fault::new(
                            "eval.string_index",
                            format!(
                                "{i} is not the start of a character in a string of {} bytes",
                                s.len()
                            ),
                        )
                    })?;
                Word::char(c)
            }
            Substring => {
                let (i, j) = (self.int(a[0])?, self.int(a[1])?);
                let s = self.str(a[2])?;
                let ok = |k: i64| usize::try_from(k).ok().filter(|k| s.is_char_boundary(*k));
                let sub = match (ok(i), ok(j)) {
                    (Some(i), Some(j)) if i <= j => s[i..j].to_string(),
                    _ => {
                        return Err(Fault::new(
                            "eval.string_index",
                            format!(
                                "{i}..{j} is not a range of characters in a string of {} bytes",
                                s.len()
                            ),
                        ));
                    }
                };
                self.string(sub)
            }
            CharToInt => Word::int(self.char(a[0])? as i64),
            IntToChar => {
                let n = self.int(a[0])?;
                let c = u32::try_from(n)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or_else(|| {
                        Fault::new(
                            "eval.invalid_char",
                            format!("{n} is not a Unicode scalar value"),
                        )
                    })?;
                Word::char(c)
            }
            CharToString => {
                let c = self.char(a[0])?;
                self.string(c.to_string())
            }
            BytesLength => Word::int(self.bytes(a[0])?.len() as i64),
            BytesGet => {
                let i = self.int(a[0])?;
                let bs = self.bytes(a[1])?;
                Word::int(i64::from(bs[index(bs.len(), i)?]))
            }
            BytesSlice => {
                let (i, j) = (self.int(a[0])?, self.int(a[1])?);
                let bs = self.bytes(a[2])?;
                let n = bs.len();
                let ok = |k: i64| usize::try_from(k).ok().filter(|k| *k <= n);
                let sub = match (ok(i), ok(j)) {
                    (Some(i), Some(j)) if i <= j => bs[i..j].to_vec(),
                    _ => {
                        return Err(Fault::new(
                            "eval.index_out_of_bounds",
                            format!("{i}..{j} is not a range of bytes of length {n}"),
                        ));
                    }
                };
                self.heap.alloc(Obj::Bytes(sub))
            }
            BytesAppend => {
                let (x, y) = (self.bytes(a[0])?, self.bytes(a[1])?);
                let n = x.len().saturating_add(y.len());
                if n > self.max_alloc {
                    return Err(out_of_memory("a byte string", n, self.max_alloc));
                }
                self.reserve(n.div_ceil(8))?;
                let v = [x, y].concat();
                self.heap.alloc(Obj::Bytes(v))
            }
            StringToBytes => {
                let v = self.str(a[0])?.as_bytes().to_vec();
                self.heap.alloc(Obj::Bytes(v))
            }
            BytesToString => {
                let s = String::from_utf8(self.bytes(a[0])?.to_vec()).ok();
                let w = s.map(|s| self.string(s));
                self.option(w)
            }
            BytesFromArray => {
                let xs = self.array(a[0])?;
                if xs.len() > self.max_alloc {
                    return Err(out_of_memory("a byte string", xs.len(), self.max_alloc));
                }
                let mut v = Vec::with_capacity(xs.len());
                for (k, w) in xs.iter().enumerate() {
                    let Decoded::Int(n) = w.decode() else {
                        return Err(Fault::internal("expected an Int"));
                    };
                    let b = u8::try_from(n).map_err(|_| {
                        Fault::new(
                            "eval.bad_byte",
                            format!("element {k} is {n}, which is not a byte (0..=255)"),
                        )
                    })?;
                    v.push(b);
                }
                self.reserve(v.len().div_ceil(8))?;
                self.heap.alloc(Obj::Bytes(v))
            }
            BytesToArray => {
                let bs = self.bytes(a[0])?;
                if bs.len() > self.max_alloc {
                    return Err(out_of_memory("an array", bs.len(), self.max_alloc));
                }
                self.reserve(bs.len())?;
                let ws = bs.iter().map(|b| Word::int(i64::from(*b))).collect();
                self.heap.alloc(Obj::Array(ws))
            }
            ArrayNew => {
                let n = self.int(a[0])?;
                let n = usize::try_from(n).map_err(|_| {
                    Fault::new(
                        "eval.index_out_of_bounds",
                        format!("cannot make an array of length {n}"),
                    )
                })?;
                if n > self.max_alloc {
                    return Err(out_of_memory("an array", n, self.max_alloc));
                }
                self.reserve(n)?;
                // The array stores its element `n` times.
                let count = u32::try_from(n).unwrap_or(u32::MAX);
                self.heap.inc_by(a[1], count)?;
                self.heap.alloc(Obj::Array(vec![a[1]; n]))
            }
            ArrayLength => Word::int(self.array(a[0])?.len() as i64),
            ArrayGet => {
                let i = self.int(a[0])?;
                let xs = self.array(a[1])?;
                let w = xs[index(xs.len(), i)?];
                self.heap.inc(w)?;
                w
            }
            ArraySet => {
                let i = self.int(a[0])?;
                let xs = self.array_mut(a[2])?;
                let k = index(xs.len(), i)?;
                let old = std::mem::replace(&mut xs[k], a[1]);
                // Inc before dec, so that storing a value over itself never frees it.
                self.heap.inc(a[1])?;
                self.heap.dec(old)?;
                Word::UNIT
            }
            ArrayPush => {
                let max = self.max_alloc;
                let xs = self.array_mut(a[1])?;
                if xs.len() >= max {
                    return Err(out_of_memory("an array", xs.len() + 1, max));
                }
                xs.push(a[0]);
                self.heap.grew(1);
                self.heap.inc(a[0])?;
                Word::UNIT
            }
            RefNew => {
                self.heap.inc(a[0])?;
                self.heap.alloc(Obj::Ref(a[0]))
            }
            RefGet => {
                let w = match self.heap.get(a[0]) {
                    Some(Obj::Ref(x)) => *x,
                    _ => return Err(Fault::internal("expected a Ref")),
                };
                self.heap.inc(w)?;
                w
            }
            RefSet => {
                let old = match self.heap.get_mut(a[1]) {
                    Some(Obj::Ref(x)) => std::mem::replace(x, a[0]),
                    _ => return Err(Fault::internal("expected a Ref")),
                };
                self.heap.inc(a[0])?;
                self.heap.dec(old)?;
                Word::UNIT
            }
            Print | Println | Eprint | Eprintln => {
                let mut s = self.str(a[0])?.to_string();
                if p == Println || p == Eprintln {
                    s.push('\n');
                }
                if p == Print || p == Println {
                    self.io.print(&s);
                } else {
                    self.io.eprint(&s);
                }
                Word::UNIT
            }
            ReadLine => {
                let line = self
                    .io
                    .read_line()
                    .map_err(|m| Fault::new("eval.io", format!("cannot read stdin: {m}")))?;
                let w = line.map(|s| self.string(s));
                self.option(w)
            }
            ReadFile | WriteFile | AppendFile | ReadFileBytes | WriteFileBytes | ListDir
            | FileInfo | RealPath => {
                let r = self.fs_prim(p, a);
                return self.noted(p, a, r);
            }
            Args => {
                let ws: Vec<Word> = self
                    .io
                    .args()
                    .into_iter()
                    .map(|s| self.heap.alloc(Obj::Str(s)))
                    .collect();
                self.heap.alloc(Obj::Array(ws))
            }
            EnvVar => {
                let v = os::env_var(self.str(a[0])?);
                if let (Some(_), Some(f)) = (&v, &self.env_read) {
                    f.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                let w = v.map(|s| self.string(s));
                self.option(w)
            }
            Cwd => {
                let virt = match &self.fs {
                    FsPolicy::Open => None,
                    FsPolicy::Confined(s) => s.cwd(),
                };
                let d = match virt {
                    None => os::cwd(),
                    Some(c) => c
                        .to_str()
                        .map(str::to_string)
                        .ok_or_else(|| "the working directory is not valid UTF-8".to_string()),
                }
                .map_err(|m| {
                    Fault::new("eval.io", format!("cannot read the working directory: {m}"))
                })?;
                self.string(d)
            }
            Sleep => {
                let ms = self.int(a[0])?;
                let now = self.clock.now();
                match self.task().sleep_until {
                    Some(at) if now >= at => self.task_mut().sleep_until = None,
                    Some(at) => {
                        // Woken early: wait again for the same deadline.
                        self.set_timer(at);
                        return Ok(PrimResult::Park(Wait::Retry(Key::Timer, "sleep")));
                    }
                    None if ms > 0 => {
                        let at = now.saturating_add(ms as u64).min(INT_MAX as u64);
                        self.task_mut().sleep_until = Some(at);
                        self.set_timer(at);
                        return Ok(PrimResult::Park(Wait::Retry(Key::Timer, "sleep")));
                    }
                    None => {}
                }
                Word::UNIT
            }
            NowMs => Word::int(self.clock.now() as i64),
            WallMs => Word::int(self.clock.wall()),
            RandomSeed => {
                let v = getrandom::u64()
                    .map_err(|e| Fault::internal(format!("cannot read OS entropy: {e}")))?;
                Word::int(v as i64) // the encoding drops bit 63: a 63-bit Int
            }
            Spawn => self.spawn(a[1], a[0])?,
            Await => return self.await_task(a[0]),
            Yield => Word::UNIT,
            Chan => {
                let n = self.int(a[0])?;
                self.chan(n)?
            }
            Send => return self.send(a[1], a[0]),
            Recv => return self.recv(a[0]),
            Close => self.close(a[0])?,
            Mutex => self.mutex(a[0])?,
            Scope | WithMutex | Timeout | Race | CatchFault | Within => {
                return Err(Fault::internal("a group primitive reached prim dispatch"));
            }
            Cancel => {
                let id = self.task_of(a[0])?;
                self.request_cancel(id);
                Word::UNIT
            }
            Exit => return Ok(PrimResult::Exit(self.int(a[0])?)),
            Panic => return Err(Fault::new("eval.panic", self.str(a[0])?.to_string())),
            Hole => {
                return Err(Fault::new(
                    "eval.hole",
                    format!(
                        "reached hole {}: code not written yet; fill it (`todo` lists it)",
                        self.str(a[0])?
                    ),
                ));
            }
            NetResolve | TcpConnect | TcpListen | TcpAccept | TcpRead | TcpWrite | TcpShutdown
            | TcpClose | ListenerClose | ConnAddrs | ListenerAddr => {
                let r = self.net_prim(p, a);
                return self.noted(p, a, r);
            }
            TlsConnect | TlsRead | TlsWrite | TlsClose | TlsInfo => {
                let r = self.tls_prim(p, a);
                return self.noted(p, a, r);
            }
        };
        Ok(if p.yields() {
            PrimResult::Yield(v)
        } else {
            PrimResult::Value(v)
        })
    }

    /// The file builtins (F1).
    fn fs_prim(&mut self, p: Prim, a: &[Word]) -> Result<PrimResult, Fault> {
        use Prim::*;
        let v = match p {
            ReadFile => {
                let path = self.str(a[0])?.to_string();
                let r = self
                    .fs_path("read-file", &path, Access::Read)
                    .and_then(|p| os::read_file(&p));
                let r = r.map(|s| self.string(s));
                self.io_result(r)
            }
            WriteFile | AppendFile => {
                let s = self.str(a[0])?.to_string();
                let path = self.str(a[1])?.to_string();
                let prim = if p == AppendFile {
                    "append-file"
                } else {
                    "write-file"
                };
                let r = self
                    .fs_path(prim, &path, Access::Write)
                    .and_then(|q| os::write_file(&q, &s, p == AppendFile))
                    .map(|()| Word::UNIT);
                self.io_result(r)
            }
            ReadFileBytes => {
                let path = self.str(a[0])?.to_string();
                let r = self
                    .fs_path("read-file-bytes", &path, Access::Read)
                    .and_then(|p| os::read_file_bytes(&p));
                let r = r.map(|b| self.heap.alloc(Obj::Bytes(b)));
                self.io_result(r)
            }
            WriteFileBytes => {
                let b = self.bytes(a[0])?.to_vec();
                let path = self.str(a[1])?.to_string();
                let r = self
                    .fs_path("write-file-bytes", &path, Access::Write)
                    .and_then(|p| os::write_file_bytes(&p, &b, false))
                    .map(|()| Word::UNIT);
                self.io_result(r)
            }
            ListDir => {
                let path = self.str(a[0])?.to_string();
                let r = self
                    .fs_path("list-dir", &path, Access::Read)
                    .and_then(|p| os::list_dir(&p));
                let r = r.map(|names| {
                    let ws: Vec<Word> = names.into_iter().map(|s| self.string(s)).collect();
                    self.heap.alloc(Obj::Array(ws))
                });
                self.io_result(r)
            }
            FileInfo => {
                let path = self.str(a[0])?.to_string();
                let r = self
                    .fs_path("file-info", &path, Access::Read)
                    .and_then(|p| os::file_info(&p));
                let r = r.map(|st| {
                    let fields = vec![
                        Word::int(st.size),
                        Word::bool(st.is_dir),
                        Word::int(st.mtime_ms),
                    ];
                    self.pctor(PreludeCtor::FileInfo, fields)
                });
                self.io_result(r)
            }
            RealPath => {
                let path = self.str(a[0])?.to_string();
                let r = self
                    .fs_path("real-path", &path, Access::Read)
                    .and_then(|p| os::real_path(&p))
                    .and_then(|c| self.fs_resolved("real-path", &path, c));
                let r = r.map(|s| self.string(s));
                self.io_result(r)
            }
            _ => return Err(Fault::internal("not a file primitive")),
        };
        Ok(if p.yields() {
            PrimResult::Yield(v)
        } else {
            PrimResult::Value(v)
        })
    }

    /// Tells the run's io that file or network builtin `p` on arguments `a` completed with `r`
    /// (D2b B7), and returns `r`. Only when the io logs (`Machine.logs`: an ordinary run
    /// builds nothing, B15). Not when it parked (it runs again when woken), faulted, or was
    /// refused by the run's policy (it did nothing); nor for the builtins that only read a
    /// socket's addresses or TLS details. Clears `refused` in every case.
    fn noted(
        &mut self,
        p: Prim,
        a: &[Word],
        r: Result<PrimResult, Fault>,
    ) -> Result<PrimResult, Fault> {
        use crate::debug::IoKind::{File, Network};
        use Prim::*;
        if std::mem::take(&mut self.refused)
            || !self.logs
            || !matches!(r, Ok(PrimResult::Value(_) | PrimResult::Yield(_)))
        {
            return r;
        }
        let (kind, write, target) = match p {
            ReadFile | ReadFileBytes | ListDir | FileInfo | RealPath => {
                (File, false, self.text(a[0]))
            }
            WriteFile | WriteFileBytes | AppendFile => (File, true, self.text(a[1])),
            NetResolve => (Network, false, self.text(a[0])),
            TcpConnect | TcpListen => (Network, true, self.host_port(a[0], a[1])),
            TcpAccept | TcpClose | ListenerClose | TcpShutdown | TlsClose => {
                (Network, true, self.sock_text(a[0]))
            }
            TcpWrite | TlsWrite => (Network, true, self.sock_text(a[1])),
            TcpRead | TlsRead => (Network, false, self.sock_text(a[1])),
            // The host it was given, and the port of the Conn it took.
            TlsConnect => (Network, true, self.tls_target(a[0], a[2])),
            _ => return r,
        };
        self.io.note(IoOp {
            kind,
            op: p.name(),
            target,
            write,
            count: 1,
        });
        r
    }

    /// The string `w` holds, if it is one.
    fn text(&self, w: Word) -> Option<String> {
        match self.heap.get(w) {
            Some(Obj::Str(s)) => Some(s.clone()),
            _ => None,
        }
    }

    /// `host:port` of a host string and a port Int (IPv6 literals bracketed).
    fn host_port(&self, host: Word, port: Word) -> Option<String> {
        let host = self.text(host)?;
        let port = self.port(port).ok()?;
        Some(if host.contains(':') {
            format!("[{host}]:{port}")
        } else {
            format!("{host}:{port}")
        })
    }

    /// The address a socket object acts on: a connection's peer, a listener's local address.
    fn sock_text(&self, w: Word) -> Option<String> {
        let Some(Obj::Conn(id) | Obj::Listener(id) | Obj::TlsConn(id)) = self.heap.get(w) else {
            return None;
        };
        let s = self.heap.sock(*id)?;
        Some(net::addr_text(s.peer.unwrap_or(s.local)))
    }

    /// `tls-connect`'s target: the server name it was given and the port of its Conn.
    fn tls_target(&self, host: Word, conn: Word) -> Option<String> {
        let host = self.text(host)?;
        let Some(Obj::Conn(id)) = self.heap.get(conn) else {
            return Some(host);
        };
        match self.heap.sock(*id).and_then(|s| s.peer) {
            Some(peer) => Some(format!("{host}:{}", peer.port())),
            None => Some(host),
        }
    }
}

/// Name-resolution threads running now, across every run in the process (`Machine::resolve`),
/// abandoned ones included.
static LIVE_RESOLVERS: std::sync::LazyLock<std::sync::Arc<std::sync::atomic::AtomicUsize>> =
    std::sync::LazyLock::new(Default::default);
/// The most resolution threads at once; past it, a lookup waits for a slot (still
/// cancellable). Abandoned threads count until their resolver returns, so the cap leaves room
/// for a burst of abandoned slow lookups (tests abandon ten 3 s ones in a row) while bounding
/// the threads a run of hung lookups can pile up.
const MAX_RESOLVERS: usize = 32;

/// What a resolution is for (`Machine::resolve_allowed`): the builtin that asked.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Resolve,
    Connect,
    Listen,
}

impl Use {
    fn builtin(self) -> &'static str {
        match self {
            Use::Resolve => "net-resolve",
            Use::Connect => "tcp-connect",
            Use::Listen => "tcp-listen",
        }
    }
}

/// The note on a run's first network refusal (N4 plan A20).
pub(crate) fn net_not_allowed(prim: &str, host: &str) -> Diagnostic {
    Diagnostic::new(
        "net.not_allowed",
        format!(
            "`{prim}` was refused for `{host}`: MCP eval and debug sessions reach only loopback"
        ),
    )
    .hint("start the server with `alang serve --allow-net` to reach other hosts")
}

/// The note on a run's first file refusal (F1 spec §7).
pub(crate) fn fs_not_allowed(prim: &str, path: &str, s: &Sandbox, v: Verdict) -> Diagnostic {
    let root = s.root();
    match v {
        Verdict::Protected => Diagnostic::new(
            "fs.not_allowed",
            format!(
                "`{prim}` was refused for `{path}`: it belongs to the codebase (the image, its log, or an export)"
            ),
        )
        // Under `--allow-fs` any other path will do, so the hint names no directory.
        .hint(if s.confines() {
            format!(
                "write elsewhere under `{}`; `alang export` updates an export",
                root.display()
            )
        } else {
            "write elsewhere; `alang export` updates an export".to_string()
        }),
        _ => Diagnostic::new(
            "fs.not_allowed",
            format!(
                "`{prim}` was refused for `{path}`: MCP eval and debug sessions use only files under `{}`",
                root.display()
            ),
        )
        .hint("start the server with `alang serve --allow-fs` to use other paths"),
    }
}

impl Machine<'_, '_, '_> {
    /// The path to open for `path`, by the run's file policy: as given under `Open`; else the
    /// sandbox's canonical path, or the IoErr to return (a refusal is recorded for the note).
    /// Its callers are wrapped in `noted`, which clears the `refused` it sets.
    fn fs_path(
        &mut self,
        prim: &'static str,
        path: &str,
        access: Access,
    ) -> Result<PathBuf, IoErr> {
        let FsPolicy::Confined(s) = &self.fs else {
            return Ok(PathBuf::from(path));
        };
        match s.resolve(path, access) {
            Ok(p) => Ok(p),
            Err(Verdict::NotFound) => Err(IoErr::NotFound),
            // Under `Open` the OS's own ELOOP text comes with ` (os error N)` appended; this
            // one is fixed, so the two policies' messages differ slightly.
            Err(Verdict::Loop) => Err(IoErr::Other("too many levels of symbolic links".into())),
            Err(v) => {
                self.refused = true;
                self.fs_refused
                    .get_or_insert_with(|| (prim, path.to_string(), v));
                Err(IoErr::Other("not allowed".into()))
            }
        }
    }

    /// `canonical`, the path the OS resolved `path` to (`real-path`), back when the sandbox lets
    /// it be seen, else refused as `fs_path` refuses an outside path (with the same note), so a
    /// result can't tell what lies outside the root. `fs_path` already refuses a path that
    /// resolves outside; this also covers a symlink changed between the two. Its caller is
    /// wrapped in `noted`, which clears the `refused` it sets.
    fn fs_resolved(
        &mut self,
        prim: &'static str,
        path: &str,
        canonical: String,
    ) -> Result<String, IoErr> {
        match &self.fs {
            FsPolicy::Confined(s) if !s.contains(std::path::Path::new(&canonical)) => {
                self.refused = true;
                self.fs_refused
                    .get_or_insert_with(|| (prim, path.to_string(), Verdict::Outside));
                Err(IoErr::Other("not allowed".into()))
            }
            _ => Ok(canonical),
        }
    }
}

/// The TLS builtins (N6), a child module so it shares this module's socket helpers.
#[path = "tls.rs"]
mod tls;

/// The network builtins (N4). The OS side is `crate::net`; the sockets live in `Heap.socks`.
impl Machine<'_, '_, '_> {
    fn net_prim(&mut self, p: Prim, a: &[Word]) -> Result<PrimResult, Fault> {
        use Prim::*;
        let v = match p {
            NetResolve => {
                let host = self.str(a[0])?.to_string();
                let Some(r) = self.resolve_allowed(Use::Resolve, &host) else {
                    return Ok(self.park_resolve("net-resolve"));
                };
                let r = r.map(|ips| {
                    let xs = ips
                        .into_iter()
                        .map(|ip| self.string(net::ip_text(ip)))
                        .collect();
                    self.heap.alloc(Obj::Array(xs))
                });
                self.net_result(r)
            }
            TcpListen => {
                let host = self.str(a[0])?.to_string();
                let port = self.port(a[1])?;
                let ips = match self.resolve_allowed(Use::Listen, &host) {
                    None => return Ok(self.park_resolve("tcp-listen")),
                    Some(Ok(ips)) => ips,
                    Some(Err(e)) => return Ok(PrimResult::Yield(self.net_result(Err(e)))),
                };
                // The limit is checked just before a socket is made: a bad host is still
                // HostNotFound at the limit.
                self.sock_room()?;
                let r = net::listen(std::net::SocketAddr::new(ips[0], port)).and_then(|s| {
                    let local = net::local_addr(&s)?;
                    let id = self.heap.add_sock(Sock::plain(Some(s), local, None));
                    Ok(self.heap.alloc(Obj::Listener(id)))
                });
                self.net_result(r)
            }
            TcpClose | ListenerClose => {
                let id = self.sock_of(a[0], p == ListenerClose)?;
                self.heap.close_sock(id);
                self.wake(Key::Sock(id, Dir::Read));
                self.wake(Key::Sock(id, Dir::Write));
                Word::UNIT
            }
            ConnAddrs => {
                let id = self.sock_of(a[0], false)?;
                let s = self.heap.sock(id).ok_or_else(freed_socket)?;
                let (local, peer) = (s.local, s.peer);
                let peer = peer.ok_or_else(|| Fault::internal("a Conn without a peer"))?;
                let l = self.addr_pair(local);
                let r = self.addr_pair(peer);
                self.pctor(PreludeCtor::Pair, vec![l, r])
            }
            ListenerAddr => {
                let id = self.sock_of(a[0], true)?;
                let local = self.heap.sock(id).ok_or_else(freed_socket)?.local;
                self.addr_pair(local)
            }
            TcpConnect => return self.tcp_connect(a[0], a[1]),
            TcpAccept => {
                let id = self.sock_of(a[0], true)?;
                let r = match self.usable_sock(id, Some(Dir::Read))? {
                    Err(e) => Err(e),
                    Ok(_) if self.heap.open_socks() >= self.max_sockets => {
                        return Err(self.too_many_socks());
                    }
                    Ok(l) => match accept(l) {
                        Err(e) if again(&e) => return Ok(park(id, Dir::Read, "tcp-accept")),
                        r => r.map_err(NetErr::from).and_then(accepted),
                    },
                };
                let r = r.map(|s| {
                    let id = self.heap.add_sock(s);
                    self.heap.alloc(Obj::Conn(id))
                });
                self.net_result(r)
            }
            TcpRead => {
                let id = self.sock_of(a[1], false)?;
                let n = self.read_size(a[0])?;
                let r = match self.usable_sock(id, Some(Dir::Read))? {
                    Err(e) => Err(e),
                    Ok(s) => match eintr(|| recv(s, n)) {
                        Err(e) if again(&e) => return Ok(park(id, Dir::Read, "tcp-read")),
                        r => r.map_err(NetErr::from),
                    },
                };
                let r = r.map(|b| self.heap.alloc(Obj::Bytes(b)));
                self.net_result(r)
            }
            TcpWrite => {
                let id = self.sock_of(a[1], false)?;
                let mut off = self.task().write_off.unwrap_or(0);
                // The write holds the slot from its start until it returns, parked or woken
                // (plan A14, refined at Task 13): released below, or by `begin_unwind`.
                if self.usable_sock(id, Some(Dir::Write))?.is_ok() {
                    self.hold_write(id);
                }
                let buf = self.bytes(a[0])?;
                // Ok(true): all sent; Ok(false): the buffer is full, park. A write that ends
                // any other way, Closed and Busy included, drops its progress (plan A15).
                let r = self.usable_sock(id, Some(Dir::Write))?.and_then(|s| {
                    loop {
                        if off >= buf.len() {
                            break Ok(true);
                        }
                        match eintr(|| send(s, &buf[off..])) {
                            Ok(0) => break Ok(false),
                            Ok(k) => off += k,
                            Err(e) if again(&e) => break Ok(false),
                            Err(e) => break Err(e.into()),
                        }
                    }
                });
                if let Ok(false) = r {
                    self.task_mut().write_off = Some(off);
                    return Ok(park(id, Dir::Write, "tcp-write"));
                }
                self.task_mut().write_off = None;
                self.release_write();
                let r = r.map(|_| Word::UNIT);
                self.net_result(r)
            }
            TcpShutdown => {
                // No slot (plan A14): under a parked write it shuts the write side, the poll
                // wakes the writer, and its next send fails, so that write ends in Reset.
                let id = self.sock_of(a[0], false)?;
                let r = self.usable_sock(id, None)?.and_then(|s| {
                    s.shutdown(std::net::Shutdown::Write)?;
                    Ok(Word::UNIT)
                });
                self.net_result(r)
            }
            _ => return Err(Fault::internal("not a network primitive")),
        };
        Ok(if p.yields() {
            PrimResult::Yield(v)
        } else {
            PrimResult::Value(v)
        })
    }

    /// The socket operation `dir` (`None`: one that takes no slot, `tcp-shutdown`) may use:
    /// `Closed` once it is closed, then `Busy` (plan A14, A15). The write slot is Busy while
    /// another task's write holds it (`Sock.writer`), from that write's start until it returns.
    /// The read slot (a read, or an accept) is Busy while another task's operation is parked on
    /// it; the waiters list may be stale, so the tasks' states decide.
    fn usable_sock(
        &self,
        id: u32,
        dir: Option<Dir>,
    ) -> Result<Result<&socket2::Socket, NetErr>, Fault> {
        let entry = self.heap.sock(id).ok_or_else(freed_socket)?;
        let Some(s) = entry.socket.as_ref() else {
            return Ok(Err(NetErr::Closed));
        };
        let Some(dir) = dir else { return Ok(Ok(s)) };
        if dir == Dir::Write {
            let busy = entry.writer.is_some_and(|t| t != self.cur);
            return Ok(if busy { Err(NetErr::Busy) } else { Ok(s) });
        }
        let key = Key::Sock(id, dir);
        let busy = self.waiters.get(&key).is_some_and(|ts| {
            ts.iter().any(|&t| {
                // The running task is never parked, so `t != self.cur` is redundant; it says
                // that a task is never Busy with itself.
                t != self.cur
                    && matches!(self.tasks[t as usize].state, State::Parked(w) if w.key() == key)
            })
        });
        Ok(if busy { Err(NetErr::Busy) } else { Ok(s) })
    }

    /// Makes the current task the writer of socket `id` (plan A14, refined at Task 13).
    fn hold_write(&mut self, id: u32) {
        let me = self.cur;
        if let Some(s) = self.heap.sock_mut(id) {
            s.writer = Some(me);
        }
        self.task_mut().writing = Some(id);
    }

    /// Frees the write slot the current task holds, if any: its write returned, or it is
    /// unwinding (`begin_unwind`).
    pub(crate) fn release_write(&mut self) {
        let me = self.cur;
        if let Some(id) = self.task_mut().writing.take()
            && let Some(s) = self.heap.sock_mut(id)
            && s.writer == Some(me)
        {
            s.writer = None;
        }
    }

    /// `tcp-connect` (plan A13): tries each resolved address in order, parking on a connect
    /// in progress (`Task.connecting` owns its socket meanwhile, A15, A17). The first success wins;
    /// if every address fails, the last error.
    fn tcp_connect(&mut self, host: Word, port: Word) -> Result<PrimResult, Fault> {
        let host = self.str(host)?.to_string();
        let port = self.port(port)?;
        // A connect saved in progress whose socket a restore could not keep (D2b B8). The
        // task keeps the entry, so unwinding frees it.
        if let Some(c) = &self.task().connecting {
            self.live_sock(c.id)?;
        }
        let (mut rest, mut last) = match self.task_mut().connecting.take() {
            // Woken: the connect finished, failed, or (a spurious wake) is still in progress.
            Some(c) => {
                let s = self.heap.sock(c.id).and_then(|s| s.socket.as_ref());
                let s = s.ok_or_else(|| Fault::internal("a connect lost its socket"))?;
                // The addresses are read only once the connect is done: a spurious wake (still
                // in progress) parks again rather than failing this address. (Not unit-tested:
                // a loopback connect can't be held in progress on demand.)
                let r = net::finish_connect(s).and_then(|done| {
                    if done {
                        conn_addrs(s).map(Some)
                    } else {
                        Ok(None)
                    }
                });
                match r {
                    Ok(None) => {
                        let id = c.id;
                        self.task_mut().connecting = Some(c);
                        return Ok(park(id, Dir::Write, "tcp-connect"));
                    }
                    Ok(Some((local, peer))) => {
                        let e = self.heap.sock_mut(c.id).ok_or_else(freed_socket)?;
                        e.local = local;
                        e.peer = Some(peer);
                        let w = self.heap.alloc(Obj::Conn(c.id));
                        let w = self.net_result(Ok(w));
                        return Ok(PrimResult::Yield(w));
                    }
                    Err(e) => {
                        self.heap.drop_sock(c.id);
                        (c.rest, Some(e))
                    }
                }
            }
            // The first attempt; later ones (above) try the addresses left, unresolved again.
            None => match self.resolve_allowed(Use::Connect, &host) {
                None => return Ok(self.park_resolve("tcp-connect")),
                Some(Ok(ips)) => {
                    // Reversed: the next address to try is last.
                    let addrs = ips.into_iter().rev().map(|ip| SocketAddr::new(ip, port));
                    (addrs.collect(), None)
                }
                Some(Err(e)) => {
                    let w = self.net_result(Err(e));
                    return Ok(PrimResult::Yield(w));
                }
            },
        };
        while let Some(addr) = rest.pop() {
            self.sock_room()?;
            match net::start_connect(addr) {
                Ok(net::Connect::Done(s)) => match conn_addrs(&s) {
                    Ok((local, peer)) => {
                        let id = self.heap.add_sock(Sock::plain(Some(s), local, Some(peer)));
                        let w = self.heap.alloc(Obj::Conn(id));
                        let w = self.net_result(Ok(w));
                        return Ok(PrimResult::Yield(w));
                    }
                    Err(e) => last = Some(e),
                },
                Ok(net::Connect::Pending(s)) => {
                    let id = self.heap.add_sock(Sock::connecting(s));
                    self.task_mut().connecting = Some(Connecting { id, rest });
                    return Ok(park(id, Dir::Write, "tcp-connect"));
                }
                Err(e) => last = Some(e),
            }
        }
        let e = last.unwrap_or(NetErr::HostNotFound);
        let w = self.net_result(Err(e));
        Ok(PrimResult::Yield(w))
    }

    /// Resolves `host` (plan A9) without blocking the scheduler. A malformed host (A7) or an IP
    /// literal resolves at once; any other name on a thread of its own, the task parking on
    /// `Key::Resolve` meanwhile, so a cancellation (a `timeout`) withdraws it at once (spec §3.3).
    /// `None`: wait (`park_resolve`); the statement runs again once the result has arrived.
    ///
    /// An abandoned thread (its task was cancelled, or the eval ended) outlives the eval until
    /// the resolver returns; its result is dropped. At most `max_resolvers` threads run at once
    /// (`MAX_RESOLVERS` across the process): past that, the lookup queues
    /// (`Resolving::Queued`), parked on `Key::Resolve` like a running one, and tries again once
    /// a slot frees up. Resolving here instead would block the whole run, and no `timeout`
    /// could fire.
    fn resolve(&mut self, host: &str) -> Option<Result<Vec<std::net::IpAddr>, NetErr>> {
        use crate::tasks::Resolving;
        match self.task_mut().resolving.as_mut() {
            Some(r @ Resolving::Running { .. }) => {
                if !r.ready() {
                    return None; // a spurious wake
                }
                return match self.task_mut().resolving.take() {
                    Some(Resolving::Running { got, .. }) => got,
                    _ => None,
                };
            }
            Some(Resolving::Queued { .. }) => self.task_mut().resolving = None, // try again
            None => {}
        }
        if net::malformed_host(host) || host.parse::<std::net::IpAddr>().is_ok() {
            return Some(net::resolve(host));
        }
        use std::sync::atomic::Ordering::SeqCst;
        let (live, cap) = (self.resolvers.clone(), self.max_resolvers);
        if live.fetch_add(1, SeqCst) >= cap {
            live.fetch_sub(1, SeqCst);
            self.task_mut().resolving = Some(Resolving::Queued { live, cap });
            return None;
        }
        let (tx, rx) = std::sync::mpsc::channel();
        /// Frees its resolver slot when dropped: when the thread ends, even by a panic, or
        /// with the closure if the thread can't start.
        struct Slot(std::sync::Arc<std::sync::atomic::AtomicUsize>);
        impl Drop for Slot {
            fn drop(&mut self) {
                self.0.fetch_sub(1, SeqCst);
            }
        }
        let (name, delay, slot) = (host.to_string(), self.resolve_delay_ms, Slot(live));
        let spawned = std::thread::Builder::new()
            .name("alang-resolve".into())
            .spawn(move || {
                let _slot = slot;
                if delay > 0 {
                    std::thread::sleep(std::time::Duration::from_millis(delay));
                }
                let r = net::resolve(&name);
                drop(_slot);
                let _ = tx.send(r); // the task may have given up
            });
        if spawned.is_err() {
            // The OS has no thread to spare (the slot was freed with the closure). Waiting for
            // one could wait forever (nothing in this run frees an OS thread), so this one
            // lookup blocks the run instead.
            return Some(net::resolve(host));
        }
        self.task_mut().resolving = Some(Resolving::Running {
            rx: std::sync::Mutex::new(rx),
            got: None,
        });
        None
    }

    /// `resolve`, filtered by the run's policy (plan A20) once the result has arrived:
    /// `net-resolve` keeps the allowed addresses, `tcp-connect` tries only those, and
    /// `tcp-listen` binds the first address only if it is allowed. Nothing allowed is
    /// `NotAllowed` (a resolution failure stays `HostNotFound`), and the run's first refusal is
    /// recorded for its note. IP literals are filtered the same way. Its callers are wrapped in
    /// `noted`, which clears the `refused` it sets.
    fn resolve_allowed(
        &mut self,
        what: Use,
        host: &str,
    ) -> Option<Result<Vec<std::net::IpAddr>, NetErr>> {
        let r = self.resolve(host)?;
        if self.net == NetPolicy::Open {
            return Some(r);
        }
        Some(r.and_then(|mut ips| {
            if what == Use::Listen {
                ips.truncate(1);
            }
            ips.retain(|&ip| net::is_loopback(ip));
            if ips.is_empty() {
                self.refused = true;
                self.net_refused
                    .get_or_insert_with(|| (what.builtin(), host.to_string()));
                return Err(NetErr::NotAllowed);
            }
            Ok(ips)
        }))
    }

    /// The run's notes: its first network refusal (plan A20), then its first file refusal
    /// (F1 spec §7), each if any.
    pub(crate) fn notes(&self) -> Vec<Diagnostic> {
        let mut notes: Vec<Diagnostic> = self
            .net_refused
            .iter()
            .map(|(prim, host)| net_not_allowed(prim, host))
            .collect();
        if let (Some((prim, path, v)), FsPolicy::Confined(s)) = (&self.fs_refused, &self.fs) {
            notes.push(fs_not_allowed(prim, path, s, *v));
        }
        notes
    }

    /// Parks the current task until its resolution's result arrives (`resolve`).
    fn park_resolve(&self, what: &'static str) -> PrimResult {
        PrimResult::Park(Wait::Retry(Key::Resolve(self.cur), what))
    }

    /// The prelude's NetError for `e` (plan A1).
    fn net_error(&mut self, e: NetErr) -> Word {
        let c = match e {
            NetErr::Refused => PreludeCtor::Refused,
            NetErr::Reset => PreludeCtor::Reset,
            NetErr::Unreachable => PreludeCtor::Unreachable,
            NetErr::HostNotFound => PreludeCtor::HostNotFound,
            NetErr::AddrInUse => PreludeCtor::AddrInUse,
            NetErr::NotAllowed => PreludeCtor::NotAllowed,
            NetErr::Closed => PreludeCtor::Closed,
            NetErr::Busy => PreludeCtor::Busy,
            NetErr::Other(m) => {
                let s = self.string(m);
                return self.pctor(PreludeCtor::NetOther, vec![s]);
            }
        };
        self.pctor(c, vec![])
    }

    /// `(Ok w)` or `(Err e)`; takes ownership of `w`.
    fn net_result(&mut self, r: Result<Word, NetErr>) -> Word {
        match r {
            Ok(w) => self.pctor(PreludeCtor::Ok, vec![w]),
            Err(e) => {
                let e = self.net_error(e);
                self.pctor(PreludeCtor::Err, vec![e])
            }
        }
    }

    /// A port argument: `net.bad_port` outside 0..=65535 (plan A11).
    fn port(&self, w: Word) -> Result<u16, Fault> {
        let p = self.int(w)?;
        u16::try_from(p)
            .map_err(|_| Fault::new("net.bad_port", format!("port {p} is outside 0..=65535")))
    }

    /// A `tcp-read` size: `net.bad_size` outside 1..=1048576 (plan A11).
    fn read_size(&self, w: Word) -> Result<usize, Fault> {
        let n = self.int(w)?;
        if (1..=1 << 20).contains(&n) {
            Ok(n as usize)
        } else {
            Err(Fault::new(
                "net.bad_size",
                format!("read size {n} is outside 1..=1048576"),
            ))
        }
    }

    /// `eval.too_many_sockets` if one more socket would take the run past its limit (A19).
    fn sock_room(&self) -> Result<(), Fault> {
        if self.heap.open_socks() >= self.max_sockets {
            return Err(self.too_many_socks());
        }
        Ok(())
    }

    fn too_many_socks(&self) -> Fault {
        Fault::new(
            "eval.too_many_sockets",
            format!(
                "more than {} sockets would be open at once",
                self.max_sockets
            ),
        )
    }

    /// The `Heap.socks` id of a Conn (or, with `listener`, a Listener); a fault if the entry
    /// is a placeholder (D2b B8).
    fn sock_of(&self, w: Word, listener: bool) -> Result<u32, Fault> {
        match (self.heap.get(w), listener) {
            (Some(Obj::Conn(id)), false) | (Some(Obj::Listener(id)), true) => self.live_sock(*id),
            _ => Err(Fault::internal(if listener {
                "expected a Listener"
            } else {
                "expected a Conn"
            })),
        }
    }

    /// `id`, or the fault of a placeholder a restored heap left for a socket it could not keep
    /// (D2b B8).
    pub(crate) fn live_sock(&self, id: u32) -> Result<u32, Fault> {
        match self.heap.sock(id).and_then(|s| s.lost) {
            Some(l) => Err(Fault::new(l.code(), l.message())),
            None => Ok(id),
        }
    }

    /// `(Pair host port)`, the host as address text (plan A9).
    fn addr_pair(&mut self, a: std::net::SocketAddr) -> Word {
        let h = self.string(net::ip_text(a.ip()));
        self.pctor(PreludeCtor::Pair, vec![h, Word::int(a.port() as i64)])
    }
}

fn freed_socket() -> Fault {
    Fault::internal("a socket object outlived its entry")
}

/// Parks the current task until socket `id` is ready for `dir`; the statement runs again.
fn park(id: u32, dir: Dir, what: &'static str) -> PrimResult {
    PrimResult::Park(Wait::Retry(Key::Sock(id, dir), what))
}

/// The socket isn't ready: park and try again.
fn again(e: &std::io::Error) -> bool {
    e.kind() == std::io::ErrorKind::WouldBlock
}

/// `f`, retried while a signal interrupts it.
fn eintr<T>(mut f: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    loop {
        match f() {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            r => return r,
        }
    }
}

/// Reads at most `n` bytes. The buffer isn't zeroed first, and it is trimmed to what arrived:
/// the heap budget counts the length.
fn recv(s: &socket2::Socket, n: usize) -> std::io::Result<Vec<u8>> {
    let mut buf = Vec::with_capacity(n);
    let k = s.recv(&mut buf.spare_capacity_mut()[..n])?;
    // SAFETY: `recv` initialized the first `k` bytes of the spare capacity.
    unsafe { buf.set_len(k) };
    buf.shrink_to_fit();
    Ok(buf)
}

/// Accepts a connection, with its peer's address. A connection that was aborted before it
/// was accepted (ECONNABORTED; EPROTO on Linux) is skipped, so one bad client doesn't fail an
/// accept loop.
fn accept(l: &socket2::Socket) -> std::io::Result<(socket2::Socket, socket2::SockAddr)> {
    loop {
        match eintr(|| l.accept()) {
            Err(e) if e.raw_os_error() == Some(libc::ECONNABORTED) => {}
            #[cfg(any(target_os = "linux", target_os = "android"))]
            Err(e) if e.raw_os_error() == Some(libc::EPROTO) => {}
            r => return r,
        }
    }
}

/// A connected socket's local and peer addresses.
fn conn_addrs(s: &socket2::Socket) -> Result<(SocketAddr, SocketAddr), NetErr> {
    let local = net::local_addr(s)?;
    let peer = s
        .peer_addr()?
        .as_socket()
        .ok_or_else(|| NetErr::Other("the peer has no IP address".into()))?;
    Ok((local, peer))
}

/// The entry of a freshly accepted connection: non-blocking, with its addresses. On Apple
/// platforms it inherits the listener's `SO_NOSIGPIPE` (plan A13).
fn accepted((s, peer): (socket2::Socket, socket2::SockAddr)) -> Result<Sock, NetErr> {
    s.set_nonblocking(true)?;
    let local = net::local_addr(&s)?;
    let peer = peer
        .as_socket()
        .ok_or_else(|| NetErr::Other("the peer has no IP address".into()))?;
    Ok(Sock::plain(Some(s), local, Some(peer)))
}

/// Sends what the socket buffer takes. On Linux, `MSG_NOSIGNAL`: a write to a reset
/// connection is `EPIPE`, not a signal (plan A13); Apple sockets have `SO_NOSIGPIPE`.
fn send(s: &socket2::Socket, buf: &[u8]) -> std::io::Result<usize> {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let flags = libc::MSG_NOSIGNAL;
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let flags = 0;
    s.send_with_flags(buf, flags)
}

/// Handlers and continuations (V7 H28): `handle`, `perform`, and calls of function values,
/// which may resume a continuation.
impl Machine<'_, '_, '_> {
    /// Calls function value `f` on `a`, consuming both, with its value going to `ret`: a
    /// closure's function is pushed; a continuation is resumed (`resume_cont`).
    pub(crate) fn call_value(
        &mut self,
        f: Word,
        a: Word,
        ret: Ret,
        at: DropAt,
    ) -> Result<(), Fault> {
        match self.heap.get(f) {
            Some(Obj::Closure { fun, .. }) => {
                let fun = *fun;
                self.push(fun, &[f, a], ret)
            }
            Some(Obj::Cont(_)) => self.resume_cont(f, a, Some(ret), at),
            _ => Err(Fault::internal("calling a non-closure")),
        }
    }

    /// `Op::Handle`: installs `rec` and runs `body` (a thunk) under it.
    fn handle(&mut self, rec: HandleRec, body: Word) -> Result<Step, Fault> {
        let k = match self.free_handles.pop() {
            Some(k) => {
                self.handles[k as usize] = Some(rec);
                k
            }
            None => {
                self.handles.push(Some(rec));
                (self.handles.len() - 1) as u32
            }
        };
        if let Err(f) = self.call_value(body, Word::UNIT, Ret::Handle(k), DropAt::Not) {
            // The body was released; so is the handler.
            let (c, _) = self.free_handle(k)?;
            if let Some(c) = c {
                self.heap.dec(c)?;
            }
            return Err(f);
        }
        Ok(Step::Go)
    }

    /// Frees handler record `k`, releasing its operation clauses. Returns its return clause
    /// (owned) and where the handle's value goes.
    pub(crate) fn free_handle(&mut self, k: u32) -> Result<(Option<Word>, Option<Ret>), Fault> {
        let rec = self
            .handles
            .get_mut(k as usize)
            .and_then(Option::take)
            .ok_or_else(|| Fault::internal(format!("handler record {k} is not in use")))?;
        self.free_handles.push(k);
        for c in rec.clauses {
            self.heap.dec(c)?;
        }
        Ok((rec.ret_clause, rec.ret))
    }

    /// `Op::Perform`: detaches the frames up to the nearest handler of `effect` into a
    /// continuation, and runs the operation's clause where the `handle` was (H28).
    fn perform(
        &mut self,
        dst: Var,
        effect: EffectId,
        index: u32,
        args: Vec<Word>,
    ) -> Result<Step, Fault> {
        let handles = &self.handles;
        let found = self.frames.iter().rposition(|f| match f.ret {
            Ret::Handle(k) => handles[k as usize]
                .as_ref()
                .is_some_and(|r| r.effect == effect),
            _ => false,
        });
        let release = |m: &mut Self, args: &[Word]| -> Result<(), Fault> {
            for a in args {
                m.heap.dec(*a)?;
            }
            Ok(())
        };
        let Some(at) = found else {
            release(self, &args)?;
            let info = &self.prog.effects[effect as usize];
            let op = info.ops.get(index as usize).map_or("?", |o| o.0.as_str());
            if let Some(Guard::Pure(_)) = self.guard {
                return Err(Fault::new(
                    "debug.eval_effect",
                    format!(
                        "`{op}` performs `{}`; debug_eval runs apart from the program's handlers",
                        info.name
                    ),
                ));
            }
            return Err(Fault::new(
                "eval.unhandled_effect",
                format!("no handler for `{op}` of `{}` is installed", info.name),
            ));
        };
        // The clause's `%apply` frame replaces the segment: check its depth while the frames
        // are still in place.
        if at + 1 > self.max_depth {
            release(self, &args)?;
            return Err(Fault::new(
                "eval.stack_overflow",
                format!("the call stack is deeper than {} frames", self.max_depth),
            ));
        }
        let Ret::Handle(k) = self.frames[at].ret else {
            unreachable!("found by its Ret::Handle")
        };
        let n = args.len() as u32;
        let apply = *self
            .prog
            .applies
            .get(&(n + 1))
            .ok_or_else(|| Fault::internal(format!("no %apply{}", n + 1)))?;
        let rec = self.handles[k as usize]
            .as_mut()
            .expect("found by its record");
        let ret = rec
            .ret
            .take()
            .ok_or_else(|| Fault::internal("an attached handler has no return"))?;
        let c = *rec
            .clauses
            .get(index as usize)
            .ok_or_else(|| Fault::internal("an operation index out of range"))?;
        let seg = self.frames.split_off(at);
        if self.track_moves {
            self.moves
                .push(Moved::Detached(seg.iter().map(|f| f.serial).collect()));
        }
        let slot = ContSlot::Suspended {
            frames: seg,
            dst,
            owner: self.cur,
        };
        let id = match self.free_conts.pop() {
            Some(id) => {
                self.conts[id as usize] = slot;
                id
            }
            None => {
                self.conts.push(slot);
                (self.conts.len() - 1) as u32
            }
        };
        let kw = self.heap.alloc(Obj::Cont(id));
        self.heap.inc(c)?;
        let mut a = Vec::with_capacity(args.len() + 2);
        a.push(c);
        a.extend(args);
        a.push(kw);
        self.push(apply, &a, ret)?;
        Ok(Step::Go)
    }

    /// Resumes continuation `kw` with `v`, consuming both; the handle's value then goes to
    /// `ret`, or (`None`, a tail call) to the top frame's, which is popped once the checks
    /// pass. A drop point (`at`). Every check runs before anything moves (H28).
    pub(crate) fn resume_cont(
        &mut self,
        kw: Word,
        v: Word,
        ret: Option<Ret>,
        at: DropAt,
    ) -> Result<(), Fault> {
        if at != DropAt::Not && !self.frames.is_empty() && self.drop_point(at)? {
            // The statement or terminator runs again after the drop.
            return Ok(());
        }
        let Some(Obj::Cont(id)) = self.heap.get(kw) else {
            return Err(Fault::internal("resuming a non-continuation"));
        };
        let id = *id as usize;
        let refused = if let Some(Guard::Pure(old)) = self.guard
            && Heap::slot(kw).is_some_and(|i| i < old)
        {
            Some(Fault::new(
                "debug.eval_effect",
                "the expression resumes a continuation of the paused program; debug_eval \
                 runs apart from the program's handlers",
            ))
        } else {
            match &self.conts[id] {
                ContSlot::Resumed => Some(Fault::new(
                    "eval.resumed_twice",
                    "this continuation was already resumed: a resumption runs at most once",
                )),
                ContSlot::Suspended { owner, .. } if *owner != self.cur => Some(Fault::new(
                    "task.not_sendable",
                    "a continuation belongs to the task that captured it",
                )),
                ContSlot::Suspended { frames, .. }
                    // A tail resume pops the resuming frame first, so it doesn't count.
                    if self.frames.len() - usize::from(ret.is_none()) + frames.len()
                        > self.max_depth =>
                {
                    Some(Fault::new(
                        "eval.stack_overflow",
                        format!("the call stack is deeper than {} frames", self.max_depth),
                    ))
                }
                ContSlot::Suspended { .. } => None,
            }
        };
        if let Some(f) = refused {
            self.heap.dec(kw)?;
            self.heap.dec(v)?;
            if ret.is_none() {
                // Paused inside the terminator, its operands consumed.
                self.pause_in_term();
            }
            return Err(f);
        }
        let ContSlot::Suspended {
            frames: mut seg,
            dst,
            ..
        } = std::mem::replace(&mut self.conts[id], ContSlot::Resumed)
        else {
            unreachable!("checked above")
        };
        let ret = match ret {
            Some(r) => r,
            None => self.frames.pop().expect("a frame is running").ret,
        };
        let Ret::Handle(b) = seg[0].ret else {
            return Err(Fault::internal(
                "a continuation's bottom frame is not a handled body",
            ));
        };
        self.handles[b as usize]
            .as_mut()
            .ok_or_else(|| Fault::internal("a suspended body lost its handler"))?
            .ret = Some(ret);
        seg.last_mut().expect("a segment has frames").locals[dst as usize] = v;
        if self.track_moves {
            self.moves.push(Moved::Attached {
                serials: seg.iter().map(|f| f.serial).collect(),
                dropping: false,
            });
        }
        self.frames.append(&mut seg);
        self.heap.dec(kw)
    }

    /// Leaves the top frame paused inside its terminator (pc past the block's end), after the
    /// terminator's consuming operands were released: `owned_in` then excludes them.
    pub(crate) fn pause_in_term(&mut self) {
        let prog = self.prog;
        let fr = self.frame();
        fr.pc = prog.funs[fr.fun as usize].blocks[fr.block as usize]
            .stmts
            .len()
            + 1;
    }
}

/// The references a frame of `fun` at `(block, pc)` owns (`finished`: stopped between
/// statements; see `alang_lower::owned_at` and `owned_between`). A pc past the block's end is
/// a frame paused inside its terminator (a tail resume that faulted, H28): everything the
/// statements left, except the terminator's consuming operands, which were released.
pub(crate) fn owned_in(
    fun: &alang_lower::Fun,
    live: &[BTreeSet<Var>],
    block: BlockId,
    pc: usize,
    finished: bool,
) -> Vec<Var> {
    let b = &fun.blocks[block as usize];
    if pc <= b.stmts.len() {
        return if finished {
            alang_lower::owned_between(fun, live, block, pc)
        } else {
            alang_lower::owned_at(fun, live, block, pc)
        };
    }
    let mut owned = alang_lower::owned_between(fun, live, block, b.stmts.len());
    let consumed: Vec<Var> = match &b.term {
        Term::TailCallClosure { clo, arg } => vec![*clo, *arg],
        Term::TailCall { args, .. } | Term::Jump { args, .. } => args.clone(),
        Term::Ret(x) => vec![*x],
        _ => Vec::new(),
    };
    for c in consumed {
        if let Some(i) = owned.iter().position(|v| *v == c) {
            owned.remove(i);
        }
    }
    owned
}

/// Why `debug_eval` never runs `prim`, if it doesn't. These are exactly the built-ins whose V3
/// row has `io` ("performs io") or `async` ("is async"), the labels `debug_probe_held` refuses
/// statically (`Prim::is_io` and `is_async` are pinned to those rows by a test). The dynamic
/// check is the backstop for effects the static one cannot see: calls through function values
/// whose rows are open (a closure in the paused heap reached through a parameter). The other
/// labels: `exn` and `div` are allowed; `st` is allowed except writes to old objects
/// (`check_guard`).
fn always_impure(prim: Prim) -> Option<&'static str> {
    if prim.is_io() {
        Some("performs io")
    } else if prim.is_async() {
        Some("is async")
    } else {
        None
    }
}

#[cfg(test)]
pub(crate) mod hook_tests {
    use std::time::Duration;

    use alang_store::Codebase;
    use alang_types::check_expr;

    use super::*;

    struct Count {
        before: usize,
        after: usize,
        faults: usize,
    }
    impl Hook for Count {
        const ACTIVE: bool = true;
        fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
            if m.at_instruction() {
                self.before += 1;
            }
            Ok(())
        }
        fn after(&mut self, _m: &mut Machine) -> Result<(), Fault> {
            self.after += 1;
            Ok(())
        }
        fn fault(&mut self, _m: &mut Machine, _f: &Fault) -> Result<(), Fault> {
            self.faults += 1;
            Ok(())
        }
    }

    /// `expr` lowered against a codebase holding `defs`.
    pub(crate) fn lowered(defs: &str, expr: &str) -> Program {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(defs).unwrap();
        let cx = cb.eval_context().unwrap();
        let e = alang_syntax::parse_expr(expr).unwrap();
        let e = cx.resolve_expr(&Default::default(), &e).unwrap();
        let checked = check_expr(cx.env(), &e).unwrap();
        alang_lower::lower(&cb, &cx.convert(&checked).unwrap()).unwrap()
    }

    /// Captured io that counts the notes it gets, and says it logs as `logs` says.
    struct Noting {
        out: CapturedIo,
        logs: bool,
        notes: usize,
    }
    impl Io for Noting {
        fn print(&mut self, s: &str) {
            self.out.print(s);
        }
        fn eprint(&mut self, s: &str) {
            self.out.eprint(s);
        }
        fn read_line(&mut self) -> Result<Option<String>, String> {
            self.out.read_line()
        }
        fn args(&self) -> Vec<String> {
            self.out.args()
        }
        fn logs(&self) -> bool {
            self.logs
        }
        fn note(&mut self, _op: IoOp) {
            self.notes += 1;
        }
    }

    /// A file builtin is noted only to an io that logs (D2b B7, B15): an ordinary run builds
    /// no `IoOp`.
    #[test]
    fn only_an_io_that_logs_gets_notes() {
        let prog = lowered("", "(file-info \"/\")");
        for logs in [false, true] {
            let cfg = Config::default();
            let mut budget = Budget::new(&cfg);
            let mut io = Noting {
                out: CapturedIo::default(),
                logs,
                notes: 0,
            };
            let (r, _) = run(&prog, &mut io, &cfg, &mut budget);
            assert!(r.is_ok());
            assert_eq!(io.notes, usize::from(logs));
        }
    }

    #[test]
    fn a_hook_sees_every_instruction_step_and_every_fault() {
        let prog = lowered("(def f (fn (x) (/ 10 x)))", "(f 0)");
        let cfg = Config::default();
        let mut budget = Budget::new(&cfg);
        let mut io = CapturedIo::default();
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Count {
            before: 0,
            after: 0,
            faults: 0,
        };
        let r = m.run_with(&mut h, &|_| Ok(Vec::new()));
        assert_eq!(r.unwrap_err().code, "eval.div_by_zero");
        assert_eq!(h.faults, 1);
        assert!(h.before > 3 && h.after >= h.before - 1);
    }

    #[test]
    fn a_hook_sees_a_deadlock() {
        let prog = lowered("", "(let ((c (chan 0))) (recv c))");
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Count {
            before: 0,
            after: 0,
            faults: 0,
        };
        let r = m.run_with(&mut h, &|_| Ok(Vec::new()));
        assert_eq!(r.unwrap_err().code, "deadlock");
        assert_eq!(h.faults, 1);
    }

    #[test]
    fn frames_get_fresh_serials() {
        let prog = lowered("(def f (fn (n) (if (< n 1) 0 (f (- n 1)))))", "(f 3)");
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        struct Serials(Vec<u64>);
        impl Hook for Serials {
            const ACTIVE: bool = true;
            fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
                if let Some(fr) = m.frames.last()
                    && self.0.last() != Some(&fr.serial)
                {
                    self.0.push(fr.serial);
                }
                Ok(())
            }
            fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
                Ok(())
            }
            fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
                Ok(())
            }
        }
        let mut h = Serials(Vec::new());
        m.run_with(&mut h, &|_| Ok(Vec::new())).unwrap();
        // The entry, then `f` four times by tail call: each a new frame.
        assert_eq!(h.0.len(), 5, "{:?}", h.0);
        assert!(h.0.windows(2).all(|w| w[0] < w[1]));
    }

    const ASK: &str = "(effect Ask (ask : (-> Int)))";

    #[test]
    fn a_perform_with_no_handler_faults_with_a_trace() {
        // Checked programs can't reach it (H8): retarget the perform at an effect nobody handles.
        let mut prog = lowered(ASK, "(handle (ask) (ask (k) (k 1)))");
        let mut other = prog.effects[0].clone();
        other.name = "Other".into();
        prog.effects.push(other);
        for f in &mut prog.funs {
            for b in &mut f.blocks {
                for st in &mut b.stmts {
                    if let Stmt::Let(_, Op::Perform { effect, .. }) = st {
                        *effect = 1;
                    }
                }
            }
        }
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let f = m.run_with(&mut NoHook, &|_| Ok(Vec::new())).unwrap_err();
        assert_eq!(f.code, "eval.unhandled_effect");
        assert_eq!(f.message, "no handler for `ask` of `Other` is installed");
        assert!(!f.trace.is_empty());
    }

    struct Moves(Vec<Moved>);
    impl Hook for Moves {
        const ACTIVE: bool = true;
        fn before(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
            Ok(())
        }
        fn moved(&mut self, _: &Machine, ev: Moved) {
            self.0.push(ev);
        }
    }

    fn moves(expr: &str) -> Vec<Moved> {
        let prog = lowered(ASK, expr);
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Moves(Vec::new());
        m.run_with(&mut h, &|_| Ok(Vec::new())).unwrap();
        h.0
    }

    #[test]
    fn a_hook_sees_detach_attach_and_drop() {
        let ms = moves("(handle (+ (ask) (ask)) (ask (k) (k 1)))");
        let kinds: Vec<&str> = ms
            .iter()
            .map(|m| match m {
                Moved::Detached(_) => "detached",
                Moved::Attached {
                    dropping: false, ..
                } => "attached",
                Moved::Attached { dropping: true, .. } => "dropping",
            })
            .collect();
        assert_eq!(kinds, ["detached", "attached", "detached", "attached"]);
        let bottoms: Vec<u64> = ms
            .iter()
            .map(|m| match m {
                Moved::Detached(s) | Moved::Attached { serials: s, .. } => s[0],
            })
            .collect();
        assert!(bottoms.iter().all(|b| *b == bottoms[0]), "{ms:?}");
        let ms = moves("(handle (+ (ask) 1) (ask (k) 0))");
        assert!(
            matches!(&ms[..], [Moved::Detached(d), Moved::Attached { serials, dropping: true }] if d == serials),
            "{ms:?}"
        );
    }

    #[test]
    fn a_drop_whose_owner_has_ended_is_abandoned_in_place() {
        // H29: no task is left to unwind it in, so its segment is released where it is.
        let prog = lowered("", "1");
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        m.tasks.push(Task::new("expr".into()));
        let mut ended = Task::new("t".into());
        ended.state = crate::tasks::State::Done;
        m.tasks.push(ended);
        m.conts.push(ContSlot::Suspended {
            frames: Vec::new(),
            dst: 0,
            owner: 1,
        });
        let k = m.heap.alloc(Obj::Cont(0));
        m.heap.dec(k).unwrap();
        assert_eq!(m.heap.dropped, [0]);
        m.route_drops().unwrap();
        assert!(matches!(m.conts[0], ContSlot::Resumed));
        assert_eq!(m.free_conts, [0]);
        assert!(m.tasks[1].pending_drops.is_empty());
        // A live owner gets its drop.
        m.tasks[1].state = crate::tasks::State::Runnable;
        m.conts[0] = ContSlot::Suspended {
            frames: Vec::new(),
            dst: 0,
            owner: 1,
        };
        m.heap.dropped.push(0);
        m.route_drops().unwrap();
        assert_eq!(m.tasks[1].pending_drops, [0]);
    }

    #[test]
    fn budget_shift_moves_the_deadline() {
        let cfg = Config {
            timeout: Duration::from_millis(10),
            ..Config::default()
        };
        let mut b = Budget::new(&cfg);
        b.shift(Duration::from_secs(60));
        assert!(b.remaining() > Duration::from_secs(59));
    }

    /// Records the run's phase and how many arguments the machine holds at each step, and
    /// counts the `applying` calls.
    struct Peek(Vec<(RunPhase, usize)>, usize);
    impl Hook for Peek {
        const ACTIVE: bool = true;
        fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
            self.0.push((m.phase, m.pending_args.len()));
            Ok(())
        }
        fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
            Ok(())
        }
        fn applying(&mut self, m: &mut Machine, i: usize, n: usize) {
            self.1 += 1;
            // The argument being applied is no longer held; the phase already counts it.
            assert_eq!(m.phase, RunPhase::Applying { next: i + 1, n });
            assert_eq!(m.pending_args.len(), n - i - 1);
        }
    }

    /// The run's phase is machine state (D2b B3): while the first of three arguments is
    /// applied, the other two are held by the machine.
    #[test]
    fn the_arguments_not_applied_yet_are_machine_state() {
        let prog = lowered("(def add3 (fn (a b c) (+ a (+ b c))))", "add3");
        let cfg = Config::default();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Peek(Vec::new(), 0);
        let r = m.run_with(&mut h, &|_| {
            Ok(vec![Word::int(1), Word::int(2), Word::int(3)])
        });
        assert!(matches!(r, Ok(Outcome::Value(w)) if w == Word::int(6)));
        assert_eq!(h.1, 3, "each argument is applied once");
        assert!(h.0.contains(&(RunPhase::Entry, 0)));
        assert!(h.0.contains(&(RunPhase::Applying { next: 1, n: 3 }, 2)));
        assert!(h.0.contains(&(RunPhase::Applying { next: 2, n: 3 }, 1)));
        assert!(h.0.contains(&(RunPhase::Applying { next: 3, n: 3 }, 0)));
        // In order: the entry, then each argument.
        let phases: Vec<_> = h.0.iter().map(|(p, _)| *p).collect();
        assert!(phases.is_sorted_by_key(|p| match p {
            RunPhase::Entry => 0,
            RunPhase::Applying { next, .. } => *next,
        }));
    }

    /// Stops the run at the top of `drive` once `at` says so, taking the arguments the
    /// machine holds (what a snapshot would copy, B2/B3), so nothing is released.
    struct StopAt {
        at: fn(&Machine, usize) -> bool,
        seen: usize,
        held: Option<Vec<Word>>,
    }
    impl Hook for StopAt {
        const ACTIVE: bool = true;
        fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
            self.seen += 1;
            if self.held.is_none() && (self.at)(m, self.seen) {
                self.held = Some(std::mem::take(&mut m.pending_args));
                return Err(Fault::new("test.stop", "stopped"));
            }
            Ok(())
        }
        fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
            Ok(())
        }
    }

    /// A run stopped at the top of `drive` (in the entry or while applying an argument) and
    /// continued with `continue_shown_with` gives the uninterrupted run's value, with no leaks
    /// (D2b B2, B3).
    #[test]
    fn a_run_continues_from_the_top_of_drive_in_its_phase() {
        let prog = lowered(
            "(def len3 (fn (a b c) (+ (string-length a) (+ (string-length b) (string-length c)))))",
            "len3",
        );
        let cfg = Config {
            check_leaks: true,
            ..Config::default()
        };
        let args = |i: &mut Inputs| {
            let h = i.heap();
            Ok(["a", "bb", "ccc"]
                .map(|s| h.alloc(Obj::Str(s.into())))
                .to_vec())
        };
        let stops: [fn(&Machine, usize) -> bool; 3] = [
            // The entry's first step: it stops whatever the entry's length.
            |m, seen| m.phase == RunPhase::Entry && seen == 1,
            |m, _| m.phase == RunPhase::Applying { next: 1, n: 3 },
            |m, _| m.phase == RunPhase::Applying { next: 2, n: 3 },
        ];
        for at in stops {
            let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
            let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
            let mut h = StopAt {
                at,
                seen: 0,
                held: None,
            };
            let r = m.run_shown_with(&mut h, &args, None);
            assert_eq!(r.unwrap_err().code, "test.stop");
            let phase = m.phase;
            m.pending_args = h.held.take().unwrap();
            let r = m.continue_shown_with(&mut Peek(Vec::new(), 0), &args, None);
            assert_eq!(r.unwrap(), Shown::Value("6".into()), "stopped in {phase:?}");
            assert_eq!(m.heap.live(), 0, "stopped in {phase:?}");
        }
    }
}

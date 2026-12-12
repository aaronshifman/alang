//! Bounding evaluation (steps and wall-clock time), and runtime faults.

use std::time::{Duration, Instant};

use alang_store::{Hash, NodeId};

use crate::control::Halt;

/// Which hosts the network builtins may reach (N4 plan A20).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum NetPolicy {
    /// Any host: the CLI, checks and native builds.
    #[default]
    Open,
    /// Loopback addresses only (127.0.0.0/8, `::1`, `::ffff:127.0.0.0/104`): MCP eval and
    /// debug sessions, unless the server runs with `--allow-net`. A refusal is
    /// `(Err (NotAllowed))`, and the run's first one is noted (`net.not_allowed`).
    Loopback,
}

/// Which paths the file builtins may use (F1 spec §4).
#[derive(Debug, Clone, Default)]
pub enum FsPolicy {
    /// Any path, handed to the OS as given: the CLI, checks, splices and native builds.
    #[default]
    Open,
    /// By the sandbox: only under its root and never a protected file (MCP eval and debug
    /// sessions), or, built with `Sandbox::protect_only` (`--allow-fs`), any path but a
    /// protected one. A refusal is `(Err (Other "not allowed"))`, and the run's first one is
    /// noted (`fs.not_allowed`).
    Confined(std::sync::Arc<crate::sandbox::Sandbox>),
}

#[derive(Debug, Clone)]
pub struct Config {
    pub max_steps: u64,
    pub timeout: Duration,
    /// The most elements an array (or bytes a string built by `string-append`, or a byte
    /// string built by `bytes-append` or `bytes-from-array`) may hold.
    pub max_alloc: usize,
    /// The most frames the stack may hold.
    pub max_depth: usize,
    /// The most words the heap's live objects may hold, approximately (fields, elements,
    /// string bytes / 8, plus a header word each). Past it, evaluation fails with
    /// `eval.out_of_memory`.
    pub max_heap_words: usize,
    /// The most bytes of output captured; the rest is dropped and counted in a marker.
    pub max_stdout: usize,
    /// After a normal return, fail with `internal` if objects other than those in Ref/Array
    /// cycles remain. Tests turn this on.
    pub check_leaks: bool,
    /// Never hand out a freed heap slot again, so a use after free hits a dead slot and fails
    /// deterministically with `internal` instead of aliasing a reused object. Tests turn this on.
    pub no_reuse: bool,
    /// Seeds the scheduler's choices: the same seed gives the same interleaving (spec §7.1).
    pub seed: u64,
    /// Use wall time for `sleep`, `now-ms`, `wall-ms` and `timeout`. By default the clock is
    /// virtual: time stands still while tasks run, and jumps to the next timer when all wait.
    pub real_clock: bool,
    /// The most tasks alive at once, counting the entry (spec §7.1).
    pub max_tasks: usize,
    /// Asked from outside to stop (an MCP cancellation): the run ends with `eval.cancelled`
    /// (C5 plan, A3, A4).
    pub halt: Option<Halt>,
    /// The run is a splice expanding (spec §7.3): io primitives fault with `splice.io`.
    pub splice: bool,
    /// The most sockets open at once, counting connects in progress (N4 plan A19). Past it,
    /// the run faults with `eval.too_many_sockets`.
    pub max_sockets: usize,
    /// Which hosts `net-resolve`, `tcp-connect` and `tcp-listen` may reach (N4 plan A20).
    pub net: NetPolicy,
    /// Which paths read-file, write-file, list-dir, file-info … may use (F1).
    pub fs: FsPolicy,
    /// Set when env-var returns (Some _), so the MCP log can redact the call (F1 spec §6).
    pub env_read: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// Tests only: each name resolution sleeps this long first, on its own thread, standing in
    /// for a slow resolver.
    #[doc(hidden)]
    pub resolve_delay_ms: u64,
    /// Tests only: the most resolver threads this run may have at once, counted for this run
    /// alone. `None`: the process-wide cap, shared by every run.
    #[doc(hidden)]
    pub max_resolvers: Option<usize>,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_steps: 10_000_000,
            timeout: Duration::from_secs(5),
            max_alloc: 100_000_000,
            max_depth: 1_000_000,
            max_heap_words: 50_000_000,
            max_stdout: 1 << 20,
            check_leaks: false,
            no_reuse: false,
            seed: 0,
            real_clock: false,
            max_tasks: 10_000,
            halt: None,
            splice: false,
            max_sockets: 1024,
            net: NetPolicy::Open,
            fs: FsPolicy::Open,
            env_read: None,
            resolve_delay_ms: 0,
            max_resolvers: None,
        }
    }
}

impl Config {
    /// The configuration a splice runs under: this one's budgets and halt, with the virtual
    /// clock, seed 0 and io refused. An expansion then depends only on the member, whatever
    /// options the eval came with (C5 plan, A6, A9).
    pub fn for_splice(&self) -> Config {
        Config {
            splice: true,
            seed: 0,
            real_clock: false,
            // Splices can't do io, so they read no env var.
            env_read: None,
            ..self.clone()
        }
    }
}

/// One frame of a fault's backtrace: the node it was at, in `member`'s body (or, for `None`,
/// the evaluated expression's).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Site {
    pub member: Option<(Hash, u32)>,
    pub node: NodeId,
}

/// A runtime fault. The machine fills in `origin`, `fun` and `def` from the faulting frame.
#[derive(Debug, Clone, PartialEq)]
pub struct Fault {
    pub code: &'static str,
    pub message: String,
    /// The definition to blame.
    pub origin: Option<(Hash, u32)>,
    /// The Low IR function that was running (e.g. `len` or `len/fn2`).
    pub fun: String,
    /// The definition to blame by name: `expr` when no definition is running.
    pub def: String,
    /// The definition that spawned the faulting task, when it was not the entry.
    pub task: Option<String>,
    /// The faulting task's id, when it was not the entry (set with `task`).
    pub task_id: Option<u32>,
    /// The fault reached the entry by unwinding every task, so the heap holds only what the
    /// globals keep (nothing, once they are released). `eval` checks leaks then, too.
    pub unwound: bool,
    /// Where the faulting task was, innermost first: at most 6 innermost and 2 outermost sites.
    pub trace: Vec<Site>,
    /// The sites left out of `trace` between its innermost and outermost ones.
    pub elided: usize,
}

impl Fault {
    pub fn new(code: &'static str, message: impl Into<String>) -> Fault {
        Fault {
            code,
            message: message.into(),
            origin: None,
            fun: String::new(),
            def: String::new(),
            task: None,
            task_id: None,
            unwound: false,
            trace: Vec::new(),
            elided: 0,
        }
    }

    pub fn internal(message: impl Into<String>) -> Fault {
        Fault::new("internal", message)
    }

    /// Whether the fault ends the whole run at once instead of unwinding its task (C2 plan, R8).
    /// `exit` is not a fault here: it ends the run as `Outcome::Exited`.
    pub fn ends_run(&self) -> bool {
        matches!(
            self.code,
            "internal"
                | "splice.io"
                | "eval.budget_exceeded"
                | "eval.timeout"
                | "eval.cancelled"
                | "eval.out_of_memory"
                | "eval.too_many_tasks"
                | "deadlock"
        )
    }

    /// Whether a `catch-fault` may catch the fault (N7a): not one that ends the run, nor a stack
    /// overflow, nor a typed hole (TH1), which a handler must not hide. Natively a stack
    /// overflow ends the run (a guard-page signal), so it is never caught here either: the fault
    /// unwinds its task as any other does, and nothing stops it on its way out of the run (a
    /// scope or an `await` raises it again).
    pub fn catchable(&self) -> bool {
        !self.ends_run() && self.code != "eval.stack_overflow" && self.code != "eval.hole"
    }
}

/// Counts steps, and checks the deadline and the halt every 4096 steps.
#[derive(Clone)]
pub struct Budget {
    steps: u64,
    max: u64,
    deadline: Instant,
    timeout: Duration,
    halt: Option<Halt>,
}

impl Budget {
    pub fn new(cfg: &Config) -> Budget {
        Budget {
            steps: 0,
            max: cfg.max_steps,
            deadline: Instant::now() + cfg.timeout,
            timeout: cfg.timeout,
            halt: cfg.halt.clone(),
        }
    }

    pub fn charge(&mut self) -> Result<(), Fault> {
        self.steps += 1;
        if self.steps > self.max {
            return Err(Fault::new(
                "eval.budget_exceeded",
                format!("evaluation took more than {} steps", self.max),
            ));
        }
        if self.steps.is_multiple_of(4096) {
            self.poll()?;
        }
        Ok(())
    }

    /// Fails if the run was halted.
    pub fn halted(&self) -> Result<(), Fault> {
        if self.halt.as_ref().is_some_and(Halt::is_requested) {
            return Err(cancelled_fault());
        }
        Ok(())
    }

    /// Fails if the run was halted or is past its deadline.
    pub fn poll(&self) -> Result<(), Fault> {
        self.halted()?;
        if Instant::now() > self.deadline {
            return Err(self.timeout_fault());
        }
        Ok(())
    }

    /// Sleeps `d` of real time (the real clock's waits). A halt ends it early, with
    /// `eval.cancelled`.
    pub fn sleep(&self, d: Duration) -> Result<(), Fault> {
        match &self.halt {
            Some(h) if h.sleep(d) => Err(cancelled_fault()),
            Some(_) => Ok(()),
            None => {
                std::thread::sleep(d);
                Ok(())
            }
        }
    }

    /// Moves the deadline `d` later: time spent paused in a debugger does not count.
    pub fn shift(&mut self, d: Duration) {
        self.deadline = self.deadline.checked_add(d).unwrap_or(self.deadline);
    }

    /// The time left before the deadline.
    pub fn remaining(&self) -> Duration {
        self.deadline.saturating_duration_since(Instant::now())
    }

    /// What a snapshot keeps of the budget (D2b B4): the steps taken and the time left.
    pub(crate) fn saved(&self) -> (u64, Duration) {
        (self.steps, self.remaining())
    }

    /// Restores a saved budget: `steps` taken, the deadline `left` from now.
    pub(crate) fn restore(&mut self, steps: u64, left: Duration) {
        self.steps = steps;
        self.deadline = Instant::now() + left;
    }

    pub fn timeout_fault(&self) -> Fault {
        Fault::new(
            "eval.timeout",
            format!("evaluation took longer than {:?}", self.timeout),
        )
    }
}

/// The fault of a run halted from outside (spec §7.2).
pub fn cancelled_fault() -> Fault {
    Fault::new("eval.cancelled", "evaluation was cancelled")
}

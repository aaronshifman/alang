//! Bounding evaluation (steps and wall-clock time), and runtime faults.

use std::time::{Duration, Instant};

use alang_store::Hash;

#[derive(Debug, Clone)]
pub struct Config {
    pub max_steps: u64,
    pub timeout: Duration,
    /// The most elements an array (or bytes a string built by `string-append`) may hold.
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
        }
    }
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
}

impl Fault {
    pub fn new(code: &'static str, message: impl Into<String>) -> Fault {
        Fault {
            code,
            message: message.into(),
            origin: None,
            fun: String::new(),
            def: String::new(),
        }
    }

    pub fn internal(message: impl Into<String>) -> Fault {
        Fault::new("internal", message)
    }
}

/// Counts steps, and checks the deadline every 4096 steps.
pub struct Budget {
    steps: u64,
    max: u64,
    deadline: Instant,
    timeout: Duration,
}

impl Budget {
    pub fn new(cfg: &Config) -> Budget {
        Budget {
            steps: 0,
            max: cfg.max_steps,
            deadline: Instant::now() + cfg.timeout,
            timeout: cfg.timeout,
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
        if self.steps.is_multiple_of(4096) && Instant::now() > self.deadline {
            return Err(self.timeout_fault());
        }
        Ok(())
    }

    /// The time left before the deadline.
    pub fn remaining(&self) -> Duration {
        self.deadline.saturating_duration_since(Instant::now())
    }

    pub fn timeout_fault(&self) -> Fault {
        Fault::new(
            "eval.timeout",
            format!("evaluation took longer than {:?}", self.timeout),
        )
    }
}

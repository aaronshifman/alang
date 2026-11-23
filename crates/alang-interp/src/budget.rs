//! Bounding evaluation (steps and wall-clock time), and runtime faults.

use std::time::{Duration, Instant};

use alang_store::Hash;

#[derive(Debug, Clone)]
pub struct Config {
    pub max_steps: u64,
    pub timeout: Duration,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_steps: 10_000_000,
            timeout: Duration::from_secs(5),
        }
    }
}

/// A runtime fault. The machine fills in `origin` and `fun` from the faulting frame.
#[derive(Debug, Clone, PartialEq)]
pub struct Fault {
    pub code: &'static str,
    pub message: String,
    /// The definition to blame.
    pub origin: Option<(Hash, u32)>,
    /// The Low IR function that was running (e.g. `len` or `len/fn2`).
    pub fun: String,
}

impl Fault {
    pub fn new(code: &'static str, message: impl Into<String>) -> Fault {
        Fault {
            code,
            message: message.into(),
            origin: None,
            fun: String::new(),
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
            return Err(Fault::new(
                "eval.timeout",
                format!("evaluation took longer than {:?}", self.timeout),
            ));
        }
        Ok(())
    }
}

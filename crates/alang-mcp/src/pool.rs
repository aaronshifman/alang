//! The eval pool (spec §7.2, C5 plan A1): runs leave the codebase worker, on threads of their
//! own, and `Slots` bound how many execute at once.

use alang_interp::{RUN_STACK, Slots};

/// Overrides the pool's size (a positive integer).
pub const SLOTS_VAR: &str = "ALANG_EVAL_THREADS";

/// `min(4, cores)`: each eval may hold a heap of about 400 MB.
pub fn default_slots() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4)
}

fn slots_from_env() -> Option<usize> {
    std::env::var(SLOTS_VAR)
        .ok()?
        .trim()
        .parse()
        .ok()
        .filter(|n| *n > 0)
}

#[derive(Clone)]
pub struct Pool {
    slots: Slots,
}

impl Pool {
    /// `n` slots, else `ALANG_EVAL_THREADS`, else [`default_slots`]. `Some(0)` counts as `None`:
    /// it falls back the same way.
    pub fn new(n: Option<usize>) -> Pool {
        let n = n
            .filter(|n| *n > 0)
            .or_else(slots_from_env)
            .unwrap_or_else(default_slots);
        Pool {
            slots: Slots::new(n),
        }
    }

    pub fn slots(&self) -> &Slots {
        &self.slots
    }

    /// Runs `job` on a new thread with the run stack. Queued runs wait on the slots, not on a
    /// thread: a spawn costs microseconds next to an eval.
    pub fn spawn(&self, job: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
        std::thread::Builder::new()
            .name("alang-run".into())
            .stack_size(RUN_STACK)
            .spawn(job)
            .map(|_| ())
    }
}

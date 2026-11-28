//! The eval pool (spec §7.2, C5 plan A1): runs leave the codebase worker, on threads of their
//! own, and `Slots` bound how many execute at once.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_interp::{RUN_STACK, Slots};
use alang_syntax::Diagnostic;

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

/// How many runs may wait for a slot, beyond those holding one, in a pool of `slots`: twice
/// the slots, plus 8. Past it a new `eval` or `check` is refused with `mcp.busy` (R5): each
/// waiting run holds a thread with the run stack, and a waiting check its own in-memory copy of
/// the image.
pub fn max_queued(slots: usize) -> usize {
    2 * slots + 8
}

#[derive(Clone)]
pub struct Pool {
    slots: Slots,
    /// Runs spawned and not yet finished: running, waiting for a slot, or starting.
    pending: Arc<AtomicUsize>,
}

/// Counts one pending run until dropped (when its thread ends, or a failed spawn drops it).
struct Pending(Arc<AtomicUsize>);

impl Drop for Pending {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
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
            pending: Arc::default(),
        }
    }

    /// `mcp.busy` when [`max_queued`] runs already wait for a slot. Asked on the worker before
    /// a run is prepared, and the worker spawns runs one at a time, so the bound holds.
    pub fn admit(&self) -> Result<(), Diagnostic> {
        let max = self.slots.max();
        let waiting = self.pending.load(Ordering::SeqCst).saturating_sub(max);
        if waiting < max_queued(max) {
            return Ok(());
        }
        Err(Diagnostic::new(
            "mcp.busy",
            format!("{waiting} runs are already waiting for one of the {max} eval slots"),
        )
        .hint("retry once some of the pending eval, check or debug calls have replied"))
    }

    pub fn slots(&self) -> &Slots {
        &self.slots
    }

    /// Runs `job` on a new thread with the run stack. Queued runs wait on the slots, not on a
    /// thread: a spawn costs microseconds next to an eval.
    pub fn spawn(&self, job: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
        self.pending.fetch_add(1, Ordering::SeqCst);
        let pending = Pending(Arc::clone(&self.pending));
        std::thread::Builder::new()
            .name("alang-run".into())
            .stack_size(RUN_STACK)
            .spawn(move || {
                let _pending = pending;
                job()
            })
            .map(|_| ())
    }
}

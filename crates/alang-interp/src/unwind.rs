//! Unwinding a cancelled or faulted task (spec §6.1, §6.3): its frames are popped one per step,
//! each releasing exactly the references it owns, and scopes on the way wait for their tasks.

use std::rc::Rc;

use crate::budget::Fault;
use crate::machine::{Frame, GState, Machine, Ret, Step};
use crate::tasks::{Finish, GroupId, Key, TaskId, Unwind, Wait};

/// `f`, noting how many other faults were dropped in its favour.
pub(crate) fn with_suppressed(mut f: Fault, n: usize) -> Fault {
    if n > 0 {
        f.message
            .push_str(&format!(" (and {n} more fault(s) in other tasks)"));
    }
    f
}

impl Machine<'_, '_, '_> {
    /// Starts unwinding the current task: it stops waiting, and leaves the channel it was
    /// registered on as a receiver.
    pub(crate) fn begin_unwind(&mut self, u: Unwind) {
        let me = self.cur;
        let t = self.task_mut();
        t.unwinding = Some(u);
        t.sleep_until = None;
        if let Some(at) = t.timer.take() {
            self.timers.remove(&(at, me));
            self.deadlines.remove(&(at, me));
        }
        self.leave_channel(me);
    }

    /// Unregisters `t` as a receiver, so senders stop counting on it (R7), and wakes them.
    pub(crate) fn leave_channel(&mut self, t: TaskId) {
        if let Some(c) = self.tasks[t as usize].receiving.take() {
            if let Ok(ch) = self.chan_mut(c) {
                ch.receivers.retain(|x| *x != t);
            }
            if let Ok(k) = Self::chan_key(c) {
                self.wake(k);
            }
        }
    }

    /// Releases what `fr` owns (`alang_lower::owned_at`).
    fn release_frame(&mut self, fr: &Frame) -> Result<(), Fault> {
        let prog = self.prog;
        let fun = &prog.funs[fr.fun as usize];
        let live = self
            .liveness
            .entry(fr.fun)
            .or_insert_with(|| Rc::new(alang_lower::liveness(fun)))
            .clone();
        for v in alang_lower::owned_at(fun, &live, fr.block, fr.pc) {
            self.heap.dec(fr.locals[v as usize])?;
        }
        Ok(())
    }

    /// Pops one frame of the unwinding current task.
    pub(crate) fn unwind_step(&mut self) -> Result<Step, Fault> {
        let fr = self
            .frames
            .pop()
            .ok_or_else(|| Fault::internal("an unwinding task has no frames"))?;
        self.release_frame(&fr)?;
        match fr.ret {
            Ret::Var(_) => Ok(Step::Go),
            Ret::Global(g, _) => {
                // The initializer was abandoned: a later read starts it again.
                self.globals[g as usize] = GState::Uninit;
                self.wake(Key::Global(g));
                Ok(Step::Go)
            }
            Ret::Mutex(..) => {
                // The contents stay as they were (C2 plan, R6).
                self.task_mut().lock_depth -= 1;
                Ok(Step::Go)
            }
            Ret::Scope(g, _) => self.drain(g),
            Ret::Task => {
                let fin = match self.task_mut().unwinding.take() {
                    Some(Unwind::Fault(f)) => Finish::Faulted(f),
                    _ => Finish::Cancelled,
                };
                self.end_task(self.cur, fin)?;
                Ok(Step::TaskDone)
            }
            Ret::Root => match self.task_mut().unwinding.take() {
                Some(Unwind::Fault(f)) => Ok(Step::Failed(f)),
                _ => Err(Fault::internal("the entry task was cancelled")),
            },
        }
    }

    /// Leaving scope `g` while unwinding: cancel its tasks and wait for them (not cancellable).
    /// A fault of one of them replaces a cancellation; a fault already unwinding stays.
    pub(crate) fn drain(&mut self, g: GroupId) -> Result<Step, Fault> {
        if !self.groups[g as usize].closing {
            self.groups[g as usize].closing = true;
            self.cancel_children(g);
        }
        if !self.group_done(g) {
            return Ok(Step::Park(Wait::Drain(g)));
        }
        let grp = &mut self.groups[g as usize];
        grp.open = false;
        // The body never returned, so the group holds no value of it.
        debug_assert!(grp.pending.is_none());
        let suppressed = grp.suppressed;
        if let Some(f) = grp.fault.take() {
            if matches!(self.task().unwinding, Some(Unwind::Fault(_))) {
                // The owner's own fault stays; this child fault is counted in its message.
                if let Some(Unwind::Fault(own)) = self.task_mut().unwinding.take() {
                    self.task_mut().unwinding =
                        Some(Unwind::Fault(with_suppressed(own, suppressed + 1)));
                }
            } else {
                self.task_mut().unwinding = Some(Unwind::Fault(with_suppressed(f, suppressed)));
            }
        }
        Ok(Step::Go)
    }
}

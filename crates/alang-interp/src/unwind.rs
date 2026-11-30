//! Unwinding a cancelled or faulted task (spec §6.1, §6.3): its frames are popped one per step,
//! each releasing exactly the references it owns, and scopes on the way wait for their tasks.
//!
//! Dropping a suspended continuation (V7 H29) unwinds the same way: its segment is pushed back
//! on its owner's stack at a drop point and popped frame by frame (`begin_drop`), and the task
//! carries on when the unwind is back where the drop began (`end_drop`).

use std::rc::Rc;

use alang_lower::{Op, Stmt, Term};

use crate::budget::Fault;
use crate::machine::{ContSlot, DropAt, Frame, GState, Machine, Moved, Ret, Step, owned_in};
use crate::tasks::{DropMark, Finish, GroupId, Key, State, TaskId, Then, Unwind, Wait};
use crate::value::Word;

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
        t.write_off = None;
        t.resolving = None; // the resolver thread's result is discarded
        let connecting = t.connecting.take();
        let handshake = t.tls_handshake.take();
        if let Some(at) = t.timer.take() {
            self.timers.remove(&(at, me));
            self.deadlines.remove(&(at, me));
        }
        // A connect in progress owns its socket (N4 plan A15): unwinding closes it.
        if let Some(c) = connecting {
            self.heap.drop_sock(c.id);
        }
        // So does a TLS handshake in progress (N6 plan A22).
        if let Some(id) = handshake {
            self.heap.drop_sock(id);
        }
        // A write holds its conn's write slot until it returns (plan A14): unwinding frees it.
        self.release_write();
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

    /// Releases what `fr` owns (`alang_lower::owned_at`; `owned_in` for a frame paused inside
    /// its terminator).
    fn release_frame(&mut self, fr: &Frame) -> Result<(), Fault> {
        let prog = self.prog;
        let fun = &prog.funs[fr.fun as usize];
        let live = self
            .liveness
            .entry(fr.fun)
            .or_insert_with(|| Rc::new(alang_lower::liveness(fun)))
            .clone();
        for v in owned_in(fun, &live, fr.block, fr.pc, false) {
            self.heap.dec(fr.locals[v as usize])?;
        }
        Ok(())
    }

    /// Pops one frame of the unwinding current task; or, back where a drop began, ends it.
    pub(crate) fn unwind_step(&mut self) -> Result<Step, Fault> {
        if self
            .task()
            .drops
            .last()
            .is_some_and(|d| d.base == self.frames.len())
        {
            return self.end_drop();
        }
        let fr = self
            .frames
            .pop()
            .ok_or_else(|| Fault::internal("an unwinding task has no frames"))?;
        self.release_frame(&fr)?;
        self.unwind_ret(fr.ret)
    }

    /// Unwinding past a frame that returns to `ret`.
    fn unwind_ret(&mut self, ret: Ret) -> Result<Step, Fault> {
        match ret {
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
            Ret::Task => self.unwound_end(false),
            // A canonical call's frame: `call_nested` takes the fault.
            Ret::Nested => Ok(Step::NestedUnwound),
            Ret::Root => self.unwound_end(true),
            // A handled body's bottom frame: the handler goes, and the unwind goes on into
            // whoever ran the `handle` or resumed the body (`None`: the bottom of a dropped
            // segment). A drop point (H29, 4).
            Ret::Handle(k) => {
                let (c, to) = self.free_handle(k)?;
                if let Some(c) = c {
                    self.heap.dec(c)?;
                }
                let step = match to {
                    Some(r) => self.unwind_ret(r)?,
                    None => Step::Go,
                };
                if matches!(step, Step::Go) && self.task().unwinding.is_some() {
                    self.start_drop(Then::Unwind)?;
                }
                Ok(step)
            }
        }
    }

    /// The end of a task that unwound: drops first (H29, 4), then how it ended.
    fn unwound_end(&mut self, root: bool) -> Result<Step, Fault> {
        if self.start_drop(Then::End { root, result: None })? {
            return Ok(Step::Go);
        }
        let why = self.task_mut().unwinding.take();
        if root {
            return match why {
                // A scope a drop left undrained (C3) has tasks still ending: wait for them.
                Some(Unwind::Fault(f)) if self.live != 1 => {
                    self.result = Some(Err(f));
                    Ok(Step::Park(Wait::Orphans))
                }
                Some(Unwind::Fault(f)) => Ok(Step::Failed(self.located(f))),
                _ => Err(Fault::internal("the entry task was cancelled")),
            };
        }
        // A fault a drop installed (C3) is located here, with the task that ends.
        let fin = match why {
            Some(Unwind::Fault(f)) => Finish::Faulted(self.located(f)),
            _ => Finish::Cancelled,
        };
        self.end_task(self.cur, fin)?;
        Ok(Step::TaskDone)
    }

    /// The end of a task whose first frame returned (the entry's, if `root`): `Ok` its value,
    /// `Err` the fault that rejected it. Drops queued by its last `dec`s run first, in the task
    /// (H29, 3).
    pub(crate) fn task_end(
        &mut self,
        root: bool,
        result: Result<Word, Fault>,
    ) -> Result<Step, Fault> {
        self.route_drops()?;
        if !self.task().pending_drops.is_empty() {
            self.start_drop(Then::End {
                root,
                result: Some(Box::new(result)),
            })?;
            return Ok(Step::Go);
        }
        match (root, result) {
            (true, r) if self.live != 1 => {
                // Tasks of a scope a suspended continuation holds still run (H30, Q4).
                self.result = Some(r);
                Ok(Step::Park(Wait::Orphans))
            }
            (true, Ok(v)) => Ok(Step::Finished(v)),
            (true, Err(f)) => Ok(Step::Failed(f)),
            (false, Ok(v)) => {
                self.finish_task(v)?;
                Ok(Step::TaskDone)
            }
            (false, Err(f)) => {
                self.end_task(self.cur, Finish::Faulted(f))?;
                Ok(Step::TaskDone)
            }
        }
    }

    /// Moves every queued drop to its owner's `pending_drops` (H29, I1), so a drop runs in the
    /// task that captured the continuation. A continuation already resumed has nothing to
    /// drop, and its slot is free again. One whose owner has ended (it left the task through a
    /// CAF holding a Ref or Array whose contents another task overwrote) is abandoned in place:
    /// there is no task left to unwind it in.
    pub(crate) fn route_drops(&mut self) -> Result<(), Fault> {
        while let Some(id) = self.heap.dropped.pop() {
            match &self.conts[id as usize] {
                ContSlot::Resumed => self.free_conts.push(id),
                ContSlot::Suspended { owner, .. } => {
                    let owner = *owner;
                    if self.tasks[owner as usize].state == State::Done {
                        // Its releases may queue more drops, which this loop routes too.
                        self.abandon_slot(id as usize)?;
                        self.free_conts.push(id);
                    } else {
                        self.tasks[owner as usize].pending_drops.push(id);
                    }
                }
            }
        }
        Ok(())
    }

    /// Abandons continuation `id` if it is suspended (H29, H30): its segment's frames release
    /// what they own, innermost first, and so do their handler records and scope groups. A
    /// with-mutex callback in it gives its lock back (the owner's count, as unwinding does); a
    /// CAF initializer in it is abandoned, so a later read starts it again; a scope in it is
    /// closed and its tasks cancelled. Nothing is drained and nothing waits.
    fn abandon_slot(&mut self, id: usize) -> Result<(), Fault> {
        let ContSlot::Suspended { frames, owner, .. } =
            std::mem::replace(&mut self.conts[id], ContSlot::Resumed)
        else {
            return Ok(());
        };
        for fr in frames.iter().rev() {
            self.release_frame(fr)?;
            match fr.ret {
                Ret::Handle(k) => {
                    let (c, _) = self.free_handle(k)?;
                    if let Some(c) = c {
                        self.heap.dec(c)?;
                    }
                }
                Ret::Scope(g, _) => {
                    self.cancel_children(g);
                    let grp = &mut self.groups[g as usize];
                    grp.open = false;
                    let pending = grp.pending.take();
                    let handles = std::mem::take(&mut grp.handles);
                    for w in pending.into_iter().chain(handles) {
                        self.heap.dec(w)?;
                    }
                }
                Ret::Mutex(..) => {
                    let t = &mut self.tasks[owner as usize];
                    t.lock_depth = t.lock_depth.saturating_sub(1);
                }
                // At the end of a run the globals are already released.
                Ret::Global(g, _) if (g as usize) < self.globals.len() => {
                    self.globals[g as usize] = GState::Uninit;
                    self.wake(Key::Global(g));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A drop point inside the top frame's statement or terminator (H29, 2). Whether a drop
    /// began: the statement then runs again once it is done.
    pub(crate) fn drop_point(&mut self, at: DropAt) -> Result<bool, Fault> {
        self.route_drops()?;
        if self.task().pending_drops.is_empty() || at == DropAt::Not {
            return Ok(false);
        }
        if at == DropAt::Stmt {
            self.frame().pc -= 1;
        }
        self.start_drop(Then::Stmt)
    }

    /// Starts the current task's next pending drop, if it has one, with `then` to follow.
    pub(crate) fn start_drop(&mut self, then: Then) -> Result<bool, Fault> {
        self.route_drops()?;
        if self.task().pending_drops.is_empty() {
            return Ok(false);
        }
        let id = self.task_mut().pending_drops.remove(0);
        let ContSlot::Suspended { frames: seg, .. } =
            std::mem::replace(&mut self.conts[id as usize], ContSlot::Resumed)
        else {
            return Err(Fault::internal("a pending drop is not suspended"));
        };
        // The object is gone: nothing names the slot any more.
        self.free_conts.push(id);
        if self.track_moves {
            self.moves.push(Moved::Attached {
                serials: seg.iter().map(|f| f.serial).collect(),
                dropping: true,
            });
        }
        let base = self.frames.len();
        self.frames.extend(seg);
        let t = self.task_mut();
        let saved = t.unwinding.take();
        t.drops.push(DropMark { base, saved, then });
        t.unwinding = Some(Unwind::Drop);
        Ok(true)
    }

    /// The unwind is back where the top drop began: pops its mark and goes on as it says. The
    /// drop's own fault (a child's, found while draining a scope, or C3's) is raised at the
    /// drop point, or merged into the unwind it interrupted.
    fn end_drop(&mut self) -> Result<Step, Fault> {
        let t = self.task_mut();
        let mark = t.drops.pop().expect("checked by the caller");
        let fault = match t.unwinding.take() {
            Some(Unwind::Fault(f)) => Some(f),
            _ => None,
        };
        let (unwinding, raise) = match (mark.saved, fault) {
            (saved, None) => (saved, None),
            (None, Some(f)) => (None, Some(f)),
            (Some(Unwind::Fault(own)), Some(_)) => {
                (Some(Unwind::Fault(with_suppressed(own, 1))), None)
            }
            (Some(Unwind::Cancel | Unwind::Drop), Some(f)) => (Some(Unwind::Fault(f)), None),
        };
        self.task_mut().unwinding = unwinding;
        match mark.then {
            Then::Unwind => Ok(Step::Go),
            Then::Scope(g) => match raise {
                None => self.group_wait(g),
                // As a fault of the body: its value goes, and the scope drains on the way out.
                Some(f) => {
                    if let Some(v) = self.groups[g as usize].pending.take() {
                        self.heap.dec(v)?;
                    }
                    self.task_mut().unwinding = Some(Unwind::Fault(f));
                    self.drain(g)
                }
            },
            Then::Stmt => match raise {
                None => Ok(Step::Go),
                Some(f) => {
                    self.raise_at_stmt()?;
                    Err(f)
                }
            },
            Then::End { root, result: None } => self.unwound_end(root),
            Then::End {
                root,
                result: Some(result),
            } => {
                let result = match (*result, raise) {
                    (r, None) => r,
                    (Ok(v), Some(f)) => {
                        self.heap.dec(v)?;
                        Err(self.located(f))
                    }
                    (Err(own), Some(_)) => Err(with_suppressed(own, 1)),
                };
                self.task_end(root, result)
            }
        }
    }

    /// A drop that began at a drop point faulted: the statement faults instead, as if it had
    /// (H29). Its pc is advanced again and its consuming operands are released first, so the
    /// frame is paused inside it and owns what `owned_at` says.
    fn raise_at_stmt(&mut self) -> Result<(), Fault> {
        let prog = self.prog;
        let (fun, block, pc) = {
            let fr = self.frame();
            (fr.fun, fr.block, fr.pc)
        };
        let b = &prog.funs[fun as usize].blocks[block as usize];
        let consumed: Vec<u32> = match b.stmts.get(pc) {
            Some(Stmt::Let(_, op)) => {
                self.frame().pc += 1;
                match op {
                    Op::Handle {
                        body, clauses, ret, ..
                    } => std::iter::once(*body)
                        .chain(clauses.iter().copied())
                        .chain(*ret)
                        .collect(),
                    Op::Perform { args, .. } => args.clone(),
                    Op::CallClosure { clo, arg } => vec![*clo, *arg],
                    // A yield point's primitive borrows its arguments.
                    _ => Vec::new(),
                }
            }
            Some(_) => return Err(Fault::internal("a drop point at an inc or dec")),
            None => {
                let Term::TailCallClosure { clo, arg } = &b.term else {
                    return Err(Fault::internal(
                        "a drop point at a terminator that resumes nothing",
                    ));
                };
                self.pause_in_term();
                vec![*clo, *arg]
            }
        };
        let fr = self.frames.last().expect("a frame is running");
        let words: Vec<Word> = consumed.iter().map(|v| fr.locals[*v as usize]).collect();
        for w in words {
            self.heap.dec(w)?;
        }
        Ok(())
    }

    /// Settles every continuation still suspended at the end of a run (H30): each segment's
    /// frames release what they own, innermost first, and so do their handler records and
    /// scope groups. No scope is drained: no task waits any more.
    pub(crate) fn abandon_conts(&mut self) -> Result<(), Fault> {
        for id in 0..self.conts.len() {
            self.abandon_slot(id)?;
        }
        self.heap.dropped.clear();
        for t in &mut self.tasks {
            t.pending_drops.clear();
        }
        Ok(())
    }

    /// Leaving scope `g` while unwinding: cancel its tasks and wait for them (not cancellable).
    /// A fault of one of them replaces a cancellation; a fault already unwinding stays.
    pub(crate) fn drain(&mut self, g: GroupId) -> Result<Step, Fault> {
        if !self.groups[g as usize].closing {
            self.groups[g as usize].closing = true;
            self.cancel_children(g);
        }
        if !self.group_done(g) {
            // A drop must not park while its task holds a mutex (H29, C3, Q7): it faults
            // instead, and the scope's tasks, already cancelled, end on their own. Nobody
            // waits for them any more, so a later fault of one of them is lost: it is not
            // counted in the group's `suppressed`, and nothing reports it.
            if !self.task().drops.is_empty() && self.task().lock_depth > 0 {
                self.groups[g as usize].open = false;
                let f = Fault::new(
                    "mutex.yield_while_locked",
                    "a with-mutex callback reached a yield point: dropping a continuation \
                     had to wait for the tasks of a scope it held",
                );
                let t = self.task_mut();
                t.unwinding = Some(match t.unwinding.take() {
                    Some(Unwind::Fault(own)) => Unwind::Fault(with_suppressed(own, 1)),
                    _ => Unwind::Fault(f),
                });
                return Ok(Step::Go);
            }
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

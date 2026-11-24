//! The concurrency primitives (spec §3.3–3.4) and the groups behind `scope`.

use std::collections::VecDeque;

use alang_lower::Var;

use crate::budget::Fault;
use crate::heap::{Chan, Obj};
use crate::machine::{Machine, PrimResult, Ret, Step};
use crate::tasks::{Finish, Group, GroupId, Key, State, Task, TaskId, Unwind, Wait};
use crate::unwind::with_suppressed;
use crate::value::{Decoded, Word};

/// A value with a Ref or Array reachable from it was about to cross a task boundary.
pub(crate) fn not_sendable(what: &str) -> Fault {
    Fault::new(
        "task.not_sendable",
        format!("{what} holds a Ref or Array, so it cannot be shared with another task"),
    )
}

impl Machine<'_, '_, '_> {
    fn new_group(&mut self) -> GroupId {
        self.groups.push(Group {
            owner: self.cur,
            children: Vec::new(),
            open: true,
            pending: None,
            dst: 0,
            cancelled: false,
            closing: false,
            fault: None,
            suppressed: 0,
        });
        (self.groups.len() - 1) as GroupId
    }

    /// `(scope f)`: calls `f` with a new scope; `group_wait` ends it.
    pub(crate) fn scope(&mut self, dst: Var, f: Word) -> Result<Step, Fault> {
        let g = self.new_group();
        let s = self.heap.alloc(Obj::Scope(g));
        self.heap.inc(f)?;
        let fun = self.closure_fun(f)?;
        self.push(fun, &[f, s], Ret::Scope(g, dst))?;
        Ok(Step::Go)
    }

    pub(crate) fn group_of(&self, s: Word) -> Result<GroupId, Fault> {
        match self.heap.get(s) {
            Some(Obj::Scope(g)) => Ok(*g),
            _ => Err(Fault::internal("expected a Scope")),
        }
    }

    pub(crate) fn task_of(&self, t: Word) -> Result<TaskId, Fault> {
        match self.heap.get(t) {
            Some(Obj::Task { id, .. }) => Ok(*id),
            _ => Err(Fault::internal("expected a Task")),
        }
    }

    /// `(spawn s f)`.
    pub(crate) fn spawn(&mut self, s: Word, f: Word) -> Result<Word, Fault> {
        let g = self.group_of(s)?;
        if !self.groups[g as usize].open {
            return Err(Fault::new(
                "scope.closed",
                "spawn into a scope that has already finished",
            ));
        }
        self.spawn_into(g, f, "`spawn`'s thunk")
    }

    /// Starts a task that runs `(f unit)` in group `g`. Returns its handle, an owned reference;
    /// the machine keeps another until the task ends.
    pub(crate) fn spawn_into(&mut self, g: GroupId, f: Word, what: &str) -> Result<Word, Fault> {
        if self.heap.mutable_reachable(f) {
            return Err(not_sendable(what));
        }
        if self.live >= self.max_tasks {
            return Err(Fault::new(
                "eval.too_many_tasks",
                format!("more than {} tasks would be alive at once", self.max_tasks),
            ));
        }
        let id = self.tasks.len() as TaskId;
        let handle = self.heap.alloc(Obj::Task { id, result: None });
        self.heap.inc(handle)?;
        self.heap.inc(f)?;
        let fun = self.closure_fun(f)?;
        let frame = self.new_frame(fun, &[f, Word::UNIT], Ret::Task);
        let mut t = Task::new(self.blame(&self.frames).2);
        t.frames = vec![frame];
        t.handle = handle;
        t.group = Some(g);
        t.cancel = self.groups[g as usize].cancelled;
        self.tasks.push(t);
        self.live += 1;
        self.groups[g as usize].children.push(id);
        self.runnable.push(id);
        Ok(handle)
    }

    /// `(await t)`.
    pub(crate) fn await_task(&mut self, t: Word) -> Result<PrimResult, Fault> {
        let id = self.task_of(t)?;
        match &self.tasks[id as usize].outcome {
            None => Ok(PrimResult::Park(Wait::Retry(Key::Task(id), "await"))),
            Some(Finish::Cancelled) => Err(Fault::new(
                "task.cancelled",
                "awaited a task that was cancelled",
            )),
            Some(Finish::Faulted(f)) => Err(f.clone()),
            Some(Finish::Value) => {
                let Some(Obj::Task {
                    result: Some(v), ..
                }) = self.heap.get(t)
                else {
                    return Err(Fault::internal("a finished task has no value"));
                };
                let v = *v;
                self.heap.inc(v)?;
                Ok(PrimResult::Yield(v))
            }
        }
    }

    /// The current task returned `v`: the value goes in its handle.
    pub(crate) fn finish_task(&mut self, v: Word) -> Result<(), Fault> {
        let handle = self.task().handle;
        if let Some(Obj::Task { result, .. }) = self.heap.get_mut(handle) {
            *result = Some(v);
        }
        self.end_task(self.cur, Finish::Value)
    }

    /// Marks `t` done, drops the machine's reference to its handle, and wakes its waiters. A
    /// fault fails its scope: the other tasks are cancelled, and so is the owner (C2 plan, R9).
    pub(crate) fn end_task(&mut self, t: TaskId, fin: Finish) -> Result<(), Fault> {
        let task = &mut self.tasks[t as usize];
        task.state = State::Done;
        let (handle, group) = (task.handle, task.group);
        self.live -= 1;
        self.heap.dec(handle)?;
        self.wake(Key::Task(t));
        if let Some(g) = group {
            if let Finish::Faulted(f) = &fin {
                let grp = &mut self.groups[g as usize];
                if grp.fault.is_none() {
                    grp.fault = Some(f.clone());
                } else if grp.fault.as_ref() != Some(f) {
                    // The same fault re-raised through `await` is not another one.
                    grp.suppressed += 1;
                }
                let owner = grp.owner;
                self.cancel_children(g);
                // The owner unwinds to the scope, where the cancellation becomes this fault.
                self.request_cancel(owner);
            }
            self.wake(Key::Group(g));
        }
        self.tasks[t as usize].outcome = Some(fin);
        Ok(())
    }

    pub(crate) fn group_done(&self, g: GroupId) -> bool {
        self.groups[g as usize]
            .children
            .iter()
            .all(|c| self.tasks[*c as usize].state == State::Done)
    }

    /// The owner's wait at the end of group `g`, a yield point: the scope body's value is
    /// delivered once every task in the scope has ended. A fault in one of them, or a
    /// cancellation of the owner, cancels the rest first.
    pub(crate) fn group_wait(&mut self, g: GroupId) -> Result<Step, Fault> {
        let grp = &self.groups[g as usize];
        let ready = self.task().cancel || grp.closing || grp.fault.is_some() || self.group_done(g);
        if !ready {
            return Ok(Step::Park(Wait::Group(g)));
        }
        if !self.groups[g as usize].closing {
            self.groups[g as usize].closing = true;
            self.cancel_children(g);
        }
        if !self.group_done(g) {
            return Ok(Step::Park(Wait::Group(g)));
        }
        self.close_group(g)
    }

    /// Every task of `g` has ended: deliver the body's value, or the first fault, or unwind if
    /// the owner was cancelled.
    fn close_group(&mut self, g: GroupId) -> Result<Step, Fault> {
        let cancel = self.task().cancel;
        let grp = &mut self.groups[g as usize];
        grp.open = false;
        let pending = grp.pending.take();
        let fault = grp.fault.take().map(|f| with_suppressed(f, grp.suppressed));
        let dst = grp.dst;
        if fault.is_some() || cancel {
            if let Some(v) = pending {
                self.heap.dec(v)?;
            }
            if let Some(f) = fault {
                return Err(f);
            }
            self.begin_unwind(Unwind::Cancel);
            return Ok(Step::Go);
        }
        let v = pending.ok_or_else(|| Fault::internal("a scope ended without its body's value"))?;
        self.set(dst, v);
        Ok(Step::Yield)
    }
}

impl Machine<'_, '_, '_> {
    pub(crate) fn chan_key(c: Word) -> Result<Key, Fault> {
        match c.decode() {
            Decoded::Ptr(i) => Ok(Key::Chan(i)),
            _ => Err(Fault::internal("expected a Chan")),
        }
    }

    pub(crate) fn chan_mut(&mut self, c: Word) -> Result<&mut Chan, Fault> {
        match self.heap.get_mut(c) {
            Some(Obj::Chan(ch)) => Ok(ch),
            _ => Err(Fault::internal("expected a Chan")),
        }
    }

    /// `(chan n)`.
    pub(crate) fn chan(&mut self, n: i64) -> Result<Word, Fault> {
        let cap = usize::try_from(n).map_err(|_| {
            Fault::new(
                "chan.bad_capacity",
                format!("channel capacity {n} is negative"),
            )
        })?;
        Ok(self.heap.alloc(Obj::Chan(Box::new(Chan {
            cap,
            buf: VecDeque::new(),
            closed: false,
            receivers: Vec::new(),
        }))))
    }

    /// `(send c v)`: waits while the buffer is full and nobody waits to receive (R7).
    pub(crate) fn send(&mut self, c: Word, v: Word) -> Result<PrimResult, Fault> {
        if self.heap.mutable_reachable(v) {
            return Err(not_sendable("the value sent on a channel"));
        }
        let key = Self::chan_key(c)?;
        let ch = self.chan_mut(c)?;
        if ch.closed {
            return Err(Fault::new("chan.closed", "send on a closed channel"));
        }
        if ch.buf.len() >= ch.cap.saturating_add(ch.receivers.len()) {
            return Ok(PrimResult::Park(Wait::Retry(key, "send")));
        }
        self.heap.inc(v)?;
        self.chan_mut(c)?.buf.push_back(v);
        self.wake(key);
        Ok(PrimResult::Yield(Word::UNIT))
    }

    /// `(recv c)`: `(Some v)`, or `(None)` once the channel is closed and drained.
    pub(crate) fn recv(&mut self, c: Word) -> Result<PrimResult, Fault> {
        let me = self.cur;
        let key = Self::chan_key(c)?;
        self.task_mut().receiving = None;
        let ch = self.chan_mut(c)?;
        let was_waiting = ch.receivers.contains(&me);
        ch.receivers.retain(|t| *t != me);
        if let Some(v) = ch.buf.pop_front() {
            self.wake(key);
            let w = self.option(Some(v));
            return Ok(PrimResult::Yield(w));
        }
        if ch.closed {
            let w = self.option(None);
            return Ok(PrimResult::Yield(w));
        }
        ch.receivers.push(me);
        // A sender blocked on a full rendezvous may proceed now. Only a new receiver can change
        // that: waking on a retry would let two receivers wake each other forever.
        if !was_waiting {
            self.wake(key);
        }
        self.task_mut().receiving = Some(c);
        Ok(PrimResult::Park(Wait::Retry(key, "recv")))
    }

    /// `(close c)`.
    pub(crate) fn close(&mut self, c: Word) -> Result<Word, Fault> {
        let key = Self::chan_key(c)?;
        let ch = self.chan_mut(c)?;
        if ch.closed {
            return Err(Fault::new("chan.closed", "close of a closed channel"));
        }
        ch.closed = true;
        self.wake(key);
        Ok(Word::UNIT)
    }
}

impl Machine<'_, '_, '_> {
    /// `(mutex v)`.
    pub(crate) fn mutex(&mut self, v: Word) -> Result<Word, Fault> {
        if self.heap.mutable_reachable(v) {
            return Err(not_sendable("the value stored in a mutex"));
        }
        self.heap.inc(v)?;
        Ok(self.heap.alloc(Obj::Mutex(v)))
    }

    /// `(with-mutex m f)`: calls `f` on the contents (a shared reference; R6). In M:1 the lock
    /// never blocks: its holder cannot yield, so no other task runs meanwhile.
    pub(crate) fn with_mutex(&mut self, dst: Var, m: Word, f: Word) -> Result<Step, Fault> {
        let v = match self.heap.get(m) {
            Some(Obj::Mutex(v)) => *v,
            _ => return Err(Fault::internal("expected a Mutex")),
        };
        self.heap.inc(v)?;
        self.heap.inc(f)?;
        let fun = self.closure_fun(f)?;
        self.push(fun, &[f, v], Ret::Mutex(m, dst))?;
        self.task_mut().lock_depth += 1;
        Ok(Step::Go)
    }

    /// A `with-mutex` callback returned `p`, a `Pair`.
    pub(crate) fn mutex_return(&mut self, m: Word, dst: Var, p: Word) -> Result<Step, Fault> {
        self.task_mut().lock_depth -= 1;
        let (a, b) = match self.heap.get(p) {
            Some(Obj::Ctor { fields, .. }) if fields.len() == 2 => (fields[0], fields[1]),
            _ => {
                return Err(Fault::internal(
                    "a with-mutex callback did not return a Pair",
                ));
            }
        };
        self.heap.inc(a)?;
        self.heap.inc(b)?;
        self.heap.dec(p)?;
        if self.heap.mutable_reachable(a) {
            self.heap.dec(a)?;
            self.heap.dec(b)?;
            return Err(not_sendable("the value stored in a mutex"));
        }
        let old = match self.heap.get_mut(m) {
            Some(Obj::Mutex(x)) => std::mem::replace(x, a),
            _ => return Err(Fault::internal("expected a Mutex")),
        };
        self.heap.dec(old)?;
        self.set(dst, b);
        Ok(Step::Go)
    }
}

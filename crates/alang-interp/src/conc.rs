//! The concurrency primitives (spec §3.3–3.4) and the groups behind `scope`, `timeout` and
//! `race`.

use std::collections::VecDeque;

use alang_lower::{PreludeCtor, Var};

use crate::budget::Fault;
use crate::heap::{Chan, Obj};
use crate::machine::{DropAt, Machine, PrimResult, Ret, Step};
use crate::tasks::{Finish, Group, GroupId, GroupKind, Key, State, Task, TaskId, Wait};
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
    fn new_group(&mut self, kind: GroupKind) -> GroupId {
        self.groups.push(Group {
            kind,
            owner: self.cur,
            children: Vec::new(),
            open: true,
            pending: None,
            dst: 0,
            cancelled: false,
            closing: false,
            fault: None,
            suppressed: 0,
            first: None,
            handles: Vec::new(),
        });
        (self.groups.len() - 1) as GroupId
    }

    /// `(scope f)`: calls `f` with a new scope; `group_wait` ends it.
    pub(crate) fn scope(&mut self, dst: Var, f: Word) -> Result<Step, Fault> {
        let g = self.new_group(GroupKind::Scope);
        let s = self.heap.alloc(Obj::Scope(g));
        self.heap.inc(f)?;
        // The yield point just before was the drop point.
        self.call_value(f, s, Ret::Scope(g, dst), DropAt::Not)?;
        Ok(Step::Go)
    }

    /// Starts a `timeout` or `race` group running `thunks`, and waits for it.
    fn start_group(
        &mut self,
        dst: Var,
        kind: GroupKind,
        thunks: &[Word],
        what: &str,
    ) -> Result<Step, Fault> {
        // Check everything that can fail before starting any task, so a group is never left
        // with running tasks and no owner waiting for it.
        if thunks.iter().any(|f| self.heap.mutable_reachable(*f)) {
            return Err(not_sendable(what));
        }
        if self.live + thunks.len() > self.max_tasks {
            return Err(Fault::new(
                "eval.too_many_tasks",
                format!("more than {} tasks would be alive at once", self.max_tasks),
            ));
        }
        let g = self.new_group(kind);
        self.groups[g as usize].dst = dst;
        for f in thunks {
            let h = self.spawn_into(g, *f, what)?;
            self.groups[g as usize].handles.push(h);
        }
        // Even a deadline already past waits for its late timer, so it expires only once
        // nothing else can run (R10).
        if let GroupKind::Timeout { deadline } = kind {
            self.set_deadline(deadline);
        }
        self.group_wait(g)
    }

    /// `(timeout ms f)`.
    pub(crate) fn timeout(&mut self, dst: Var, ms: i64, f: Word) -> Result<Step, Fault> {
        let deadline = self.deadline_after(ms);
        self.start_group(
            dst,
            GroupKind::Timeout { deadline },
            &[f],
            "`timeout`'s thunk",
        )
    }

    /// The clock time `ms` from now (`ms < 0` counts as 0), at most `INT_MAX`: a `timeout`'s or
    /// `within`'s deadline.
    pub(crate) fn deadline_after(&self, ms: i64) -> u64 {
        self.clock
            .now()
            .saturating_add(ms.max(0) as u64)
            .min(alang_syntax::INT_MAX as u64)
    }

    /// `(race f g)`.
    pub(crate) fn race(&mut self, dst: Var, f: Word, g: Word) -> Result<Step, Fault> {
        self.start_group(dst, GroupKind::Race, &[f, g], "`race`'s thunk")
    }

    /// Takes a finished task's value out of its handle (owned), if it has one.
    fn take_result(&mut self, h: Word) -> Option<Word> {
        match self.heap.get_mut(h) {
            Some(Obj::Task { result, .. }) => result.take(),
            _ => None,
        }
    }

    pub(crate) fn group_of(&self, s: Word) -> Result<GroupId, Fault> {
        match self.heap.get(s) {
            Some(Obj::Scope(g)) => Ok(*g),
            _ => Err(Fault::internal("expected a Scope")),
        }
    }

    /// A global holding a Ref or Array is readable by the main task only (C3 plan, A7): other
    /// tasks would share it without crossing a boundary.
    pub(crate) fn check_global_reader(&self, g: u32, w: Word) -> Result<(), Fault> {
        if self.cur != 0 && self.heap.mutable_reachable(w) {
            return Err(Fault::new(
                "task.not_sendable",
                format!(
                    "`{}` holds a Ref or Array, so only the main task can read it",
                    self.prog.globals[g as usize].name
                ),
            ));
        }
        Ok(())
    }

    /// Whether `t` descends from a task that `a` spawned at or after task id `first` (while `a`
    /// was computing a CAF).
    pub(crate) fn spawned_while(&self, a: TaskId, first: TaskId, t: TaskId) -> bool {
        let mut x = t;
        while let Some(p) = self.tasks[x as usize].parent {
            if p == a {
                return x >= first;
            }
            x = p;
        }
        false
    }

    pub(crate) fn task_of(&self, t: Word) -> Result<TaskId, Fault> {
        match self.heap.get(t) {
            Some(Obj::Task { id, .. }) => Ok(*id),
            _ => Err(Fault::internal("expected a Task")),
        }
    }

    /// `(spawn f s)`.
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
        t.parent = Some(self.cur);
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
    /// fault fails its group: the other tasks are cancelled, and a scope's owner is too (C2 plan,
    /// R9). The first task to end wins a `race`: the other is cancelled.
    pub(crate) fn end_task(&mut self, t: TaskId, fin: Finish) -> Result<(), Fault> {
        let task = &mut self.tasks[t as usize];
        task.state = State::Done;
        let (handle, group) = (task.handle, task.group);
        self.live -= 1;
        self.heap.dec(handle)?;
        self.wake(Key::Task(t));
        if self.live == 1 {
            self.wake(Key::Orphans);
        }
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
                // A scope's owner unwinds to the scope, where the cancellation becomes this
                // fault. A `timeout` or `race` owner is already waiting, and sees the fault.
                if self.groups[g as usize].kind == GroupKind::Scope {
                    self.request_scope_unwind(owner);
                }
            }
            let grp = &mut self.groups[g as usize];
            grp.first.get_or_insert(t);
            if grp.kind == GroupKind::Race {
                self.cancel_children(g);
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

    /// The owner's wait at the end of group `g`, a yield point. It is ready once every task
    /// of a scope has ended, once a `timeout`'s task has ended or its late timer has fired, or
    /// once a `race`'s first task has ended. A fault in one of them, or a cancellation of the
    /// owner, also makes it ready. The remaining tasks are then cancelled and waited for.
    pub(crate) fn group_wait(&mut self, g: GroupId) -> Result<Step, Fault> {
        let grp = &self.groups[g as usize];
        let ready = self.interrupt().is_some()
            || grp.closing
            || grp.fault.is_some()
            || match grp.kind {
                GroupKind::Scope => self.group_done(g),
                // `start_group` set the late timer; firing clears it.
                GroupKind::Timeout { deadline } => {
                    self.group_done(g) || self.task().timer != Some(deadline)
                }
                GroupKind::Race => grp.first.is_some(),
            };
        if !ready {
            return Ok(Step::Park(Wait::Group(g)));
        }
        self.clear_deadline();
        if !self.groups[g as usize].closing {
            self.groups[g as usize].closing = true;
            self.cancel_children(g);
        }
        if !self.group_done(g) {
            return Ok(Step::Park(Wait::Group(g)));
        }
        self.close_group(g)
    }

    /// Every task of `g` has ended: deliver the group's value, or the first fault, or unwind
    /// if the owner was cancelled.
    fn close_group(&mut self, g: GroupId) -> Result<Step, Fault> {
        let cancel = self.interrupt();
        let grp = &mut self.groups[g as usize];
        grp.open = false;
        let pending = grp.pending.take();
        let fault = grp.fault.take().map(|f| with_suppressed(f, grp.suppressed));
        let dst = grp.dst;
        let handles = std::mem::take(&mut grp.handles);
        let (kind, first) = (grp.kind, grp.first);
        let children = grp.children.clone();
        if fault.is_some() || cancel.is_some() {
            if let Some(v) = pending {
                self.heap.dec(v)?;
            }
            for h in handles {
                self.heap.dec(h)?;
            }
            if let Some(f) = fault {
                return Err(f);
            }
            if let Some(u) = cancel {
                self.begin_unwind(u);
            }
            return Ok(Step::Go);
        }
        let v =
            match kind {
                GroupKind::Scope => pending
                    .ok_or_else(|| Fault::internal("a scope ended without its body's value"))?,
                GroupKind::Timeout { .. } => {
                    // A task cancelled at the deadline has no value; one that completed has (R16).
                    let r = handles.first().and_then(|h| self.take_result(*h));
                    self.option(r)
                }
                GroupKind::Race => {
                    let w = first.ok_or_else(|| Fault::internal("a race ended with no winner"))?;
                    let i = children.iter().position(|c| *c == w).ok_or_else(|| {
                        Fault::internal("a race's winner is not one of its tasks")
                    })?;
                    let r = handles
                        .get(i)
                        .and_then(|h| self.take_result(*h))
                        .ok_or_else(|| Fault::internal("a race's winner has no value"))?;
                    let c = if i == 0 {
                        PreludeCtor::Left
                    } else {
                        PreludeCtor::Right
                    };
                    self.pctor(c, vec![r])
                }
            };
        for h in handles {
            self.heap.dec(h)?;
        }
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

    /// `(send v c)`: waits while the buffer is full and nobody waits to receive (R7).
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

    /// `(with-mutex f m)`: calls `f` on the contents (a shared reference; R6). In M:1 the lock
    /// never blocks: its holder cannot yield, so no other task runs meanwhile.
    pub(crate) fn with_mutex(&mut self, dst: Var, m: Word, f: Word) -> Result<Step, Fault> {
        let v = match self.heap.get(m) {
            Some(Obj::Mutex(v)) => *v,
            _ => return Err(Fault::internal("expected a Mutex")),
        };
        self.heap.inc(v)?;
        self.heap.inc(f)?;
        self.call_value(f, v, Ret::Mutex(m, dst), DropAt::Not)?;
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

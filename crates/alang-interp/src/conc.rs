//! The concurrency primitives (spec §3.3–3.4) and the groups behind `scope`.

use alang_lower::Var;

use crate::budget::Fault;
use crate::heap::Obj;
use crate::machine::{Machine, PrimResult, Ret, Step};
use crate::tasks::{Group, GroupId, Key, State, Task, TaskId, Wait};
use crate::value::Word;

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
            children: Vec::new(),
            open: true,
            pending: None,
            dst: 0,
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
        self.tasks.push(t);
        self.live += 1;
        self.groups[g as usize].children.push(id);
        self.runnable.push(id);
        Ok(handle)
    }

    /// `(await t)`.
    pub(crate) fn await_task(&mut self, t: Word) -> Result<PrimResult, Fault> {
        let id = self.task_of(t)?;
        if self.tasks[id as usize].state != State::Done {
            return Ok(PrimResult::Park(Wait::Retry(Key::Task(id), "await")));
        }
        let Some(Obj::Task {
            result: Some(v), ..
        }) = self.heap.get(t)
        else {
            return Err(Fault::internal("a task ended without a value"));
        };
        let v = *v;
        self.heap.inc(v)?;
        Ok(PrimResult::Yield(v))
    }

    /// The current task returned `v`: the value goes in its handle.
    pub(crate) fn finish_task(&mut self, v: Word) -> Result<(), Fault> {
        let handle = self.task().handle;
        if let Some(Obj::Task { result, .. }) = self.heap.get_mut(handle) {
            *result = Some(v);
        }
        self.end_task(self.cur)
    }

    /// Marks `t` done, drops the machine's reference to its handle, and wakes its waiters.
    pub(crate) fn end_task(&mut self, t: TaskId) -> Result<(), Fault> {
        let task = &mut self.tasks[t as usize];
        task.state = State::Done;
        let (handle, group) = (task.handle, task.group);
        self.live -= 1;
        self.heap.dec(handle)?;
        self.wake(Key::Task(t));
        if let Some(g) = group {
            self.wake(Key::Group(g));
        }
        Ok(())
    }

    pub(crate) fn group_done(&self, g: GroupId) -> bool {
        self.groups[g as usize]
            .children
            .iter()
            .all(|c| self.tasks[*c as usize].state == State::Done)
    }

    /// The owner's wait at the end of group `g`, a yield point: the scope body's value is
    /// delivered once every task in the scope has ended.
    pub(crate) fn group_wait(&mut self, g: GroupId) -> Result<Step, Fault> {
        if !self.group_done(g) {
            return Ok(Step::Park(Wait::Group(g)));
        }
        let grp = &mut self.groups[g as usize];
        grp.open = false;
        let v = grp
            .pending
            .take()
            .ok_or_else(|| Fault::internal("a scope ended without its body's value"))?;
        let d = grp.dst;
        self.set(d, v);
        Ok(Step::Yield)
    }
}

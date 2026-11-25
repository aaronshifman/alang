//! The scheduler's tables (spec §7.1). `machine.rs` runs one task at a time; `sched.rs`
//! switches between them.

use std::time::{Duration, Instant};

use alang_lower::Var;
use alang_syntax::INT_MAX;

use crate::budget::Fault;
use crate::machine::Frame;
use crate::os;
use crate::value::Word;

pub(crate) type TaskId = u32;
pub(crate) type GroupId = u32;

/// What a parked task waits on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Key {
    /// Only its timer wakes it.
    Timer,
    Task(TaskId),
    Group(GroupId),
    /// A channel, by heap slot.
    Chan(usize),
    /// A CAF another task is initializing.
    Global(u32),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Wait {
    /// The top frame's pc was rewound: the statement runs again when the task wakes. The text
    /// says what it waits for, for deadlock reports.
    Retry(Key, &'static str),
    /// The owner of a group, waiting for it to finish (§3.3).
    Group(GroupId),
    /// Unwinding out of a scope, waiting for its tasks to unwind (not cancellable).
    Drain(GroupId),
}

impl Wait {
    pub fn describe(self) -> &'static str {
        match self {
            Wait::Retry(_, what) => what,
            Wait::Group(_) => "the tasks it started",
            Wait::Drain(_) => "the tasks of a scope it is leaving",
        }
    }

    pub fn key(self) -> Key {
        match self {
            Wait::Retry(k, _) => k,
            Wait::Group(g) | Wait::Drain(g) => Key::Group(g),
        }
    }
}

/// Why a task is unwinding.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Unwind {
    Cancel,
    Fault(Fault),
}

/// How a task ended. A value is in its handle (`Obj::Task.result`).
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Finish {
    Value,
    Cancelled,
    Faulted(Fault),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum GroupKind {
    Scope,
    /// One task, given up on at `deadline` (clock ms).
    Timeout {
        deadline: u64,
    },
    /// Two tasks; the first to end wins.
    Race,
}

/// The tasks a `scope`, `timeout` or `race` started (spec §3.3), and what its owner needs
/// while it waits for them.
pub(crate) struct Group {
    pub kind: GroupKind,
    /// The task that opened the scope.
    pub owner: TaskId,
    pub children: Vec<TaskId>,
    /// Tasks may be spawned into it, until it finishes.
    pub open: bool,
    /// A scope body's value, once it has returned.
    pub pending: Option<Word>,
    /// Where the group's value goes in the owner's top frame.
    pub dst: Var,
    /// Its remaining tasks were cancelled; new ones start cancelled (C2 plan, R16).
    pub cancelled: bool,
    /// The owner stopped waiting for readiness and waits for every task to end.
    pub closing: bool,
    /// The first fault of a task in it, by completion order.
    pub fault: Option<Fault>,
    /// How many later faults of its tasks were dropped in favour of `fault`.
    pub suppressed: usize,
    /// The first task to end; only a `race` reads it.
    pub first: Option<TaskId>,
    /// The handles of a `timeout` or `race`'s tasks, owned by the group.
    pub handles: Vec<Word>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum State {
    Runnable,
    Parked(Wait),
    Done,
}

pub(crate) struct Task {
    /// Empty while the task runs: the machine holds its frames.
    pub frames: Vec<Frame>,
    pub state: State,
    /// The definition that spawned the task: `expr` for the entry.
    pub site: String,
    /// A pending `sleep`'s deadline, in clock ms.
    pub sleep_until: Option<u64>,
    /// The deadline of the timer the task waits on, if any. Timer entries that don't match it
    /// are stale.
    pub timer: Option<u64>,
    /// Woken from a group wait: resume it before running statements.
    pub resume: Option<Wait>,
    /// The task's handle; the machine holds a reference until the task ends. `Word::UNIT` for
    /// the entry.
    pub handle: Word,
    /// The group the task was spawned into; `None` for the entry.
    pub group: Option<GroupId>,
    /// The task that spawned this one; `None` for the entry.
    pub parent: Option<TaskId>,
    /// How many `with-mutex` callbacks are running in this task.
    pub lock_depth: u32,
    /// Cancellation was requested; it is acted on at the next yield point.
    pub cancel: bool,
    /// Why the task is unwinding, while it is.
    pub unwinding: Option<Unwind>,
    /// How the task ended, once it has.
    pub outcome: Option<Finish>,
    /// The channel this task is registered on as a receiver.
    pub receiving: Option<Word>,
}

impl Task {
    pub fn new(site: String) -> Task {
        Task {
            frames: Vec::new(),
            state: State::Runnable,
            site,
            sleep_until: None,
            timer: None,
            resume: None,
            handle: Word::UNIT,
            group: None,
            parent: None,
            lock_depth: 0,
            cancel: false,
            unwinding: None,
            outcome: None,
            receiving: None,
        }
    }
}

/// SplitMix64: the scheduler's only source of choice, so a seed fixes the interleaving.
pub(crate) struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    /// A number in `0..n` (`n > 0`).
    pub fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        (z % n as u64) as usize
    }
}

/// The clock that `sleep`, `now-ms`, `wall-ms` and `timeout` read (spec §7.1).
pub(crate) struct Clock {
    real: bool,
    start: Instant,
    /// Virtual ms since the run started.
    virt: u64,
    /// Wall time when the run started: the virtual clock's epoch (C2 plan, R12).
    epoch: i64,
}

impl Clock {
    pub fn new(real: bool) -> Clock {
        Clock {
            real,
            start: Instant::now(),
            virt: 0,
            epoch: os::wall_ms(),
        }
    }

    pub fn is_real(&self) -> bool {
        self.real
    }

    /// Milliseconds since the run started, at most `INT_MAX`.
    pub fn now(&self) -> u64 {
        if self.real {
            (self.start.elapsed().as_millis() as u64).min(INT_MAX as u64)
        } else {
            self.virt
        }
    }

    /// Milliseconds since the Unix epoch, at most `INT_MAX`.
    pub fn wall(&self) -> i64 {
        if self.real {
            os::wall_ms()
        } else {
            self.epoch.saturating_add(self.virt as i64).min(INT_MAX)
        }
    }

    /// Takes `d` off the real clock: time spent paused in a debugger is not running time, so
    /// `now-ms`, `sleep` and `timeout` do not see it (`wall-ms` does: it is the wall). The
    /// virtual clock stands still while paused anyway.
    pub fn shift(&mut self, d: Duration) {
        self.start = self.start.checked_add(d).unwrap_or(self.start);
    }

    /// Moves the virtual clock forward to `t`, but not past `INT_MAX`.
    pub fn jump(&mut self, t: u64) {
        self.virt = self.virt.max(t).min(INT_MAX as u64);
    }
}

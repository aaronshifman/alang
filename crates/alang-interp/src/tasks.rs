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
/// A `within`'s id (N7a): unique in the run.
pub(crate) type WithinId = u64;

/// What a parked task waits on.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Key {
    /// Only its timer wakes it.
    Timer,
    Task(TaskId),
    Group(GroupId),
    /// A channel, by heap slot.
    Chan(usize),
    /// A CAF another task is initializing.
    Global(u32),
    /// The tasks of a scope a suspended continuation holds: the entry waits for them (H30).
    Orphans,
    /// A socket (`Heap.socks` id) becoming readable or writable (N4 plan A18). Accept waits on
    /// `Read`; a connect in progress on `Write`.
    Sock(u32, Dir),
    /// A name resolution for this task, running on its own thread or queued for a resolver
    /// slot (`Task.resolving`).
    Resolve(TaskId),
}

/// Which readiness a socket waiter needs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Dir {
    Read,
    Write,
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
    /// The entry returned while other tasks still run: the tasks of a scope a suspended
    /// continuation holds (H30, Q4). Its value is in `Machine.result`.
    Orphans,
}

impl Wait {
    pub fn describe(self) -> &'static str {
        match self {
            Wait::Retry(_, what) => what,
            Wait::Group(_) => "the tasks it started",
            Wait::Drain(_) => "the tasks of a scope it is leaving",
            Wait::Orphans => "the tasks of a scope a suspended continuation holds",
        }
    }

    pub fn key(self) -> Key {
        match self {
            Wait::Retry(k, _) => k,
            Wait::Group(g) | Wait::Drain(g) => Key::Group(g),
            Wait::Orphans => Key::Orphans,
        }
    }
}

/// Why a task is unwinding.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Unwind {
    Cancel,
    Fault(Fault),
    /// Dropping a suspended continuation (H29): its segment unwinds above `DropMark.base`.
    Drop,
    /// A `within`'s deadline passed (N7a): the task unwinds to that `within`'s frame
    /// (`Ret::Within` with this id), which gives `None`. Other catch points pass it.
    Expire(WithinId),
}

/// A drop in progress (H29): the dropped segment's frames are those above `base`. When the
/// unwind is back at `base`, the mark pops, `saved` is restored and `then` says what follows.
#[derive(Clone)]
pub(crate) struct DropMark {
    pub base: usize,
    /// How the task was unwinding when the drop began (`None`: it was not).
    pub saved: Option<Unwind>,
    pub then: Then,
}

/// What follows a drop.
#[derive(Clone)]
pub(crate) enum Then {
    /// A drop point inside the top frame's statement at its (rewound) pc, or inside its
    /// terminator (pc at the end of the block): the statement runs again.
    Stmt,
    /// The task was unwinding: it goes on unwinding.
    Unwind,
    /// A scope's body returned (its value is the group's `pending`): the scope waits for its
    /// tasks, or, if the drop faulted, the scope unwinds as if its body had faulted (H29).
    Scope(GroupId),
    /// The task's end (the entry's, if `root`): its frames are gone. `Some`: it returned this
    /// value (or a rejected result's fault); `None`: it unwound (the reason is `saved`).
    End {
        root: bool,
        result: Option<Box<Result<Word, Fault>>>,
    },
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
/// while it waits for them. `Clone` copies owned `Word`s without `inc`: clone only as part of
/// a whole-machine save (D2b B4).
#[derive(Clone)]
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
    /// A task of a scope this task owns faulted (C2 plan, R9): it unwinds to the scope at its
    /// next yield point, as if cancelled, and the scope raises the fault. Unlike `cancel`, it
    /// is recomputed when a catch point catches (N7a): the task itself was not cancelled.
    pub scope_fault: bool,
    /// The ids of this task's `within`s whose deadlines have passed (N7a): the outermost one
    /// on the stack unwinds at the next yield point.
    pub expired: Vec<WithinId>,
    /// Why the task is unwinding, while it is.
    pub unwinding: Option<Unwind>,
    /// How the task ended, once it has.
    pub outcome: Option<Finish>,
    /// The channel this task is registered on as a receiver.
    pub receiving: Option<Word>,
    /// The drops in progress, innermost last (H29).
    pub drops: Vec<DropMark>,
    /// The ids of dropped continuations this task captured, to run at its next drop point.
    pub pending_drops: Vec<u32>,
    /// A `tcp-connect` in progress (N4 plan A15, A17): it owns its socket entry until it
    /// succeeds.
    pub connecting: Option<Connecting>,
    /// A `tls-connect` in progress (N6 plan A12): the `Heap.socks` entry of its half-made TLS
    /// socket, which no object refers to until the handshake ends. Unwinding drops it.
    pub tls_handshake: Option<u32>,
    /// How much of a parked `tcp-write`'s bytes are sent (plan A15), or of a parked
    /// `tls-write`'s plaintext handed to TLS (N6 plan A12).
    pub write_off: Option<usize>,
    /// The socket whose write slot this task's `tcp-write` holds, from the write's start until
    /// it returns (plan A14, refined at Task 13). `begin_unwind` frees it.
    pub writing: Option<u32>,
    /// A name resolution in progress, running on its own thread or queued for a resolver slot
    /// (parked on `Key::Resolve`). Unwinding drops it: a running thread finishes and its result
    /// is discarded.
    pub resolving: Option<Resolving>,
}

type Resolved = Result<Vec<std::net::IpAddr>, crate::net::NetErr>;

/// A name resolution in progress for a task.
pub(crate) enum Resolving {
    /// Every resolver slot was taken (`Machine::resolve`): the task waits for one to free up,
    /// rather than resolving on the scheduler's thread. `live` counts the running resolvers;
    /// at most `cap` run at once.
    Queued {
        live: std::sync::Arc<std::sync::atomic::AtomicUsize>,
        cap: usize,
    },
    /// A resolution's thread, and its result once the scheduler has taken it off the channel.
    /// The channel is behind a `Mutex` only so a `Task` is `Sync` (a snapshot's tasks are
    /// shared between threads, D2b B14; it never saves this variant): `ready` reaches it with
    /// `get_mut`, never locking.
    Running {
        rx: std::sync::Mutex<std::sync::mpsc::Receiver<Resolved>>,
        got: Option<Resolved>,
    },
}

impl Resolving {
    /// Whether the task should run again: a queued lookup once a slot is free (it may lose the
    /// race for it and queue again), a running one once its result has arrived (taking it off
    /// the channel). A thread that ended without sending counts as HostNotFound.
    pub fn ready(&mut self) -> bool {
        use std::sync::mpsc::TryRecvError;
        match self {
            Resolving::Queued { live, cap } => {
                live.load(std::sync::atomic::Ordering::SeqCst) < *cap
            }
            Resolving::Running { rx, got } => {
                if got.is_none() {
                    let rx = rx
                        .get_mut()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    match rx.try_recv() {
                        Ok(r) => *got = Some(r),
                        Err(TryRecvError::Disconnected) => {
                            *got = Some(Err(crate::net::NetErr::HostNotFound))
                        }
                        Err(TryRecvError::Empty) => {}
                    }
                }
                got.is_some()
            }
        }
    }
}

/// A `tcp-connect` parked while its socket connects.
#[derive(Clone)]
pub(crate) struct Connecting {
    /// The connecting socket's `Heap.socks` entry, which no object refers to (plan A17).
    pub id: u32,
    /// The addresses still to try if this one fails, reversed: the next is last. (An earlier
    /// address's error isn't kept: this one's outcome replaces it.)
    pub rest: Vec<std::net::SocketAddr>,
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
            scope_fault: false,
            expired: Vec::new(),
            unwinding: None,
            outcome: None,
            receiving: None,
            drops: Vec::new(),
            pending_drops: Vec::new(),
            connecting: None,
            tls_handshake: None,
            write_off: None,
            writing: None,
            resolving: None,
        }
    }
}

/// A task as a snapshot keeps it (D2b B4). A name resolution in progress is not kept (its
/// thread's channel can't be copied): restored, the task queues for a resolver slot again
/// (`Resolving::Queued`), so its parked statement runs again and starts a new lookup. (Left
/// `None`, the scheduler would drop the task's wait as stale, and nothing would wake it.)
pub(crate) struct SavedTask {
    /// The task, its `resolving` `None`.
    task: Task,
    /// A name resolution was in progress, queued or running.
    resolving: bool,
}

/// `Clone` copies owned `Word`s without `inc`: clone only as part of a whole-machine save
/// (D2b B4).
impl Clone for SavedTask {
    fn clone(&self) -> SavedTask {
        SavedTask {
            task: self.task.unresolved(),
            resolving: self.resolving,
        }
    }
}

impl SavedTask {
    /// The task's frames (empty while it was running).
    pub fn frames(&self) -> &[Frame] {
        &self.task.frames
    }

    /// The task again, a lookup it had in progress queued for a slot of `live` (at most
    /// `cap` at once): the restored machine's resolvers.
    pub fn restore(self, live: std::sync::Arc<std::sync::atomic::AtomicUsize>, cap: usize) -> Task {
        let mut t = self.task;
        if self.resolving {
            t.resolving = Some(Resolving::Queued { live, cap });
        }
        t
    }
}

impl Task {
    /// The task as a snapshot keeps it (D2b B4).
    pub fn save(&self) -> SavedTask {
        SavedTask {
            task: self.unresolved(),
            resolving: self.resolving.is_some(),
        }
    }

    /// A copy of the task without its name resolution. Its `Word`s are copied without `inc`.
    fn unresolved(&self) -> Task {
        let Task {
            frames,
            state,
            site,
            sleep_until,
            timer,
            resume,
            handle,
            group,
            parent,
            lock_depth,
            cancel,
            scope_fault,
            expired,
            unwinding,
            outcome,
            receiving,
            drops,
            pending_drops,
            connecting,
            tls_handshake,
            write_off,
            writing,
            resolving: _,
        } = self;
        Task {
            frames: frames.clone(),
            state: *state,
            site: site.clone(),
            sleep_until: *sleep_until,
            timer: *timer,
            resume: *resume,
            handle: *handle,
            group: *group,
            parent: *parent,
            lock_depth: *lock_depth,
            cancel: *cancel,
            scope_fault: *scope_fault,
            expired: expired.clone(),
            unwinding: unwinding.clone(),
            outcome: outcome.clone(),
            receiving: *receiving,
            drops: drops.clone(),
            pending_drops: pending_drops.clone(),
            connecting: connecting.clone(),
            tls_handshake: *tls_handshake,
            write_off: *write_off,
            writing: *writing,
            resolving: None,
        }
    }
}

/// SplitMix64: the scheduler's only source of choice, so a seed fixes the interleaving.
#[derive(Clone)]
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
#[derive(Clone)]
pub(crate) struct Clock {
    real: bool,
    start: Instant,
    /// Virtual ms since the run started.
    virt: u64,
    /// Wall time when the run started: the virtual clock's epoch (C2 plan, R12).
    epoch: i64,
    /// While a task waits on the network, the real instant the virtual clock last caught up
    /// with (N4 plan A18).
    net_mark: Option<Instant>,
}

impl Clock {
    pub fn new(real: bool) -> Clock {
        Clock {
            real,
            start: Instant::now(),
            virt: 0,
            epoch: os::wall_ms(),
            net_mark: None,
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
        if let Some(m) = self.net_mark {
            self.net_mark = Some(m.checked_add(d).unwrap_or(m));
        }
    }

    /// While a task waits on the network the virtual clock follows real time (spec §4.2, plan
    /// A18): it advances by the whole milliseconds elapsed since the mark. Otherwise it jumps
    /// between deadlines as before. The real clock is unaffected.
    pub fn net_tick(&mut self, waiting: bool) {
        if self.real || !waiting {
            self.net_mark = None;
            return;
        }
        let now = Instant::now();
        let mark = *self.net_mark.get_or_insert(now);
        let ms = now.saturating_duration_since(mark).as_millis() as u64;
        if ms > 0 {
            self.virt = self.virt.saturating_add(ms).min(INT_MAX as u64);
            self.net_mark = Some(mark + Duration::from_millis(ms));
        }
    }

    /// Moves the virtual clock forward to `t`, but not past `INT_MAX`.
    pub fn jump(&mut self, t: u64) {
        self.virt = self.virt.max(t).min(INT_MAX as u64);
    }
}

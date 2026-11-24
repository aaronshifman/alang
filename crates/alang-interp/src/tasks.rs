//! The scheduler's tables (spec §7.1). `machine.rs` runs one task at a time; `sched.rs`
//! switches between them.

use std::time::Instant;

use alang_syntax::INT_MAX;

use crate::machine::Frame;
use crate::os;

pub(crate) type TaskId = u32;

/// What a parked task waits on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Key {
    /// Only its timer wakes it.
    Timer,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Wait {
    /// The top frame's pc was rewound: the statement runs again when the task wakes. The text
    /// says what it waits for, for deadlock reports.
    Retry(Key, &'static str),
}

impl Wait {
    pub fn describe(self) -> &'static str {
        match self {
            Wait::Retry(_, what) => what,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum State {
    Runnable,
    Parked(Wait),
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
}

impl Task {
    pub fn new(site: String) -> Task {
        Task {
            frames: Vec::new(),
            state: State::Runnable,
            site,
            sleep_until: None,
            timer: None,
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

    /// Moves the virtual clock forward to `t`, but not past `INT_MAX`.
    pub fn jump(&mut self, t: u64) {
        self.virt = self.virt.max(t).min(INT_MAX as u64);
    }
}

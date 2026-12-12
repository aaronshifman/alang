//! Snapshots of a paused session (D2b A7, B4): its machine, its hook and its output, which a
//! rewind continues from on a new session thread.

use std::collections::HashMap;
use std::sync::Arc;

use alang_lower::{BlockId, Program, Var};

use super::hook::{Breaks, Point, Reported};
use super::{Args, BreakHit, Maps, Mode, Stop};
use crate::machine::{CapturedIo, Machine};
use crate::state::MachineState;
use crate::tasks::{State, TaskId};

/// A paused session's whole state (D2b A7, B4): what `Session::rewind` continues from. `Send`:
/// the front end keeps it, and rewinds to it any number of times (each rewind clones it).
#[derive(Clone)]
pub struct Snapshot {
    /// The program and its source maps: what the resumed thread runs and reports with.
    pub(crate) prog: Arc<Program>,
    pub(crate) maps: Arc<Maps>,
    /// The machine, which the resumed run continues from the top of `drive` (B2).
    pub(crate) machine: MachineState,
    /// What the hook holds between stops.
    pub(crate) hook: HookState,
    /// The output captured up to the snapshot (`HookState::reported` says how much of it the
    /// stops reported).
    pub(crate) out: CapturedIo,
    /// The stop the session was paused at: a rewind reports it again.
    pub(crate) stop: Stop,
    /// The breakpoint that made that stop: a rewind labels the stop with it again while the
    /// session still has the breakpoint.
    pub(crate) hit: Option<BreakHit>,
    /// The session's io log's length when it was taken (`IoLog::len`).
    pub(crate) io_mark: u64,
    /// The steps the run had taken.
    steps: u64,
    /// The tasks not finished yet.
    tasks: usize,
    /// About how many bytes it holds (B6).
    bytes: usize,
}

// The front end keeps snapshots and hands them to the threads that rewind to them.
const _: () = {
    const fn send<T: Send>() {}
    send::<Snapshot>();
};

impl Snapshot {
    /// A snapshot of `m`, paused at `stop` (made by breakpoint `hit`) with `hook` and the
    /// output `out`; its listing figures (B4, B6) are read from them. Taken only at a pause at the `drive` loop's
    /// boundary (B1): never inside a nested call or while frames move (`Machine::save`).
    pub(crate) fn new(
        prog: Arc<Program>,
        maps: Arc<Maps>,
        m: &Machine,
        hook: HookState,
        out: CapturedIo,
        stop: Stop,
        hit: Option<BreakHit>,
    ) -> Snapshot {
        let machine = m.save();
        let tasks = m
            .tasks
            .iter()
            .filter(|t| !matches!(t.state, State::Done))
            .count();
        let bytes = machine.estimate() + out.stdout.len() + out.stderr.len();
        Snapshot {
            prog,
            maps,
            machine,
            hook,
            out,
            stop,
            hit,
            io_mark: 0,
            steps: m.budget.saved().0,
            tasks,
            bytes,
        }
    }

    /// The stop the session was paused at.
    pub fn stop(&self) -> &Stop {
        &self.stop
    }

    /// The steps the run had taken.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// The tasks not finished yet.
    pub fn tasks(&self) -> usize {
        self.tasks
    }

    /// About how many bytes it holds (B6): the machine's estimate and the captured output.
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// The session's io log's length when it was taken: the log's entries from there on ran
    /// after it.
    pub fn io_mark(&self) -> u64 {
        self.io_mark
    }
}

/// What a session's hook holds between stops (D2b B4), saved with the machine: the step in
/// progress, the breakpoints' consulted pcs and typed conditions, the marks already passed,
/// the replay's inputs, the output reported and the watches' ids and labels. The breakpoint
/// specs are not resumed from it: a rewound session applies its current ones
/// (`Breaks::new`), keeping a condition only for an unchanged breakpoint.
#[derive(Clone)]
pub(crate) struct HookState {
    pub(super) mode: Mode,
    pub(super) from: (TaskId, usize, u64),
    pub(super) finish_into: Option<Var>,
    pub(super) finish_parked: bool,
    pub(super) pending_return: bool,
    /// The specs it had, `last` and `conds`; no index (`by_fun`).
    pub(super) breaks: Breaks,
    pub(super) top: Point,
    pub(super) passed: HashMap<TaskId, (u64, BlockId, usize, usize)>,
    pub(super) holding: bool,
    pub(super) inputs: Option<Args>,
    pub(super) reported: Reported,
    pub(super) next_watch: u32,
    pub(super) watch_labels: HashMap<u32, String>,
}

/// The io a debug session's program did, in order (D2b B7); a rewind past some of it diverges
/// the session from the world (B9). Owned by the `Session` across its threads. Operations are
/// numbered from 0 as they are logged; consecutive ones with the same `op` and `target` share
/// an entry, and once `CAP` entries are kept, later operations are only counted.
#[derive(Debug, Default)]
pub struct IoLog {
    /// The entries kept, oldest first, each with the number of its first operation.
    ops: Vec<(u64, IoOp)>,
    /// Operations ever logged.
    len: u64,
    /// Operations logged once the log was full and not kept: always the last ones.
    dropped: u64,
}

impl IoLog {
    /// The most entries the log keeps (B7).
    pub const CAP: usize = 1000;

    /// Logs `op` (its `count` is taken as 1): merged into the last entry when that entry is
    /// the operation just before with the same `op` and `target`.
    pub(crate) fn push(&mut self, op: IoOp) {
        let n = self.len;
        self.len += 1;
        if let Some((start, last)) = self.ops.last_mut()
            && *start + last.count == n
            && last.op == op.op
            && last.target == op.target
        {
            last.count += 1;
            return;
        }
        if self.ops.len() >= Self::CAP {
            self.dropped += 1;
            return;
        }
        self.ops.push((n, IoOp { count: 1, ..op }));
    }

    /// The operations ever logged: a snapshot's mark.
    pub fn len(&self) -> u64 {
        self.len
    }

    /// No operation was logged.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The operations logged from `mark` on (a `len` taken earlier): the entries kept, an
    /// entry the mark falls inside counting only its operations from the mark, and how many
    /// of them the log did not keep.
    pub fn since(&self, mark: u64) -> (Vec<IoOp>, u64) {
        // Entries end in order, so those ending after the mark are a suffix.
        let first = self
            .ops
            .partition_point(|(start, o)| start + o.count <= mark);
        let ops = self.ops[first..]
            .iter()
            .map(|(start, o)| IoOp {
                count: start + o.count - mark.max(*start),
                ..o.clone()
            })
            .collect();
        // The dropped operations are the last `dropped` logged.
        (ops, self.dropped.min(self.len.saturating_sub(mark)))
    }
}

/// What kind of io an `IoOp` is (D2b B7).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IoKind {
    /// Printing, or reading a line from stdin.
    Console,
    /// Reading or writing the file system.
    File,
    /// Resolving names, and sockets: connecting, listening, reading, writing, closing.
    Network,
}

/// One io operation a debug session's program did (D2b B7), or several in a row merged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IoOp {
    /// What it acted on.
    pub kind: IoKind,
    /// The builtin's name; `println` is logged as `print` and `eprintln` as `eprint`.
    pub op: &'static str,
    /// The path, host or address it acted on; `None` for the console.
    pub target: Option<String>,
    /// It changed something outside the program (wrote, connected, closed).
    pub write: bool,
    /// How many consecutive operations with this `op` and `target` it stands for.
    pub count: u64,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A console operation, or a file operation on `path`.
    fn op(name: &'static str, path: Option<&str>) -> IoOp {
        IoOp {
            kind: if path.is_some() {
                IoKind::File
            } else {
                IoKind::Console
            },
            op: name,
            target: path.map(str::to_string),
            write: true,
            count: 1,
        }
    }

    fn counted(o: IoOp, count: u64) -> IoOp {
        IoOp { count, ..o }
    }

    /// Consecutive operations with the same op and target merge; `since` counts a merged
    /// entry only from the mark, even when the mark falls inside it.
    #[test]
    fn since_counts_a_merged_entry_from_the_mark() {
        let mut log = IoLog::default();
        let (p, w) = (op("print", None), op("write-file", Some("a")));
        for o in [&p, &p, &w, &w, &w, &p] {
            log.push(o.clone());
        }
        // A write to another path is another entry.
        log.push(op("write-file", Some("b")));
        assert_eq!(log.len(), 7);
        assert_eq!(log.since(0).0.len(), 4);
        assert_eq!(log.since(0).0[1], counted(w.clone(), 3));
        assert_eq!(
            log.since(3),
            (
                vec![
                    counted(w.clone(), 2),
                    p.clone(),
                    op("write-file", Some("b"))
                ],
                0
            )
        );
        assert_eq!(log.since(5).0, vec![p, op("write-file", Some("b"))]);
        assert_eq!(log.since(7), (vec![], 0));
    }

    /// Past `CAP` entries the log only counts; marks still count every operation, so `since`
    /// stays right, and an operation after a dropped one does not merge into the last kept.
    #[test]
    fn the_log_keeps_at_most_cap_entries() {
        let mut log = IoLog::default();
        for i in 0..IoLog::CAP {
            let path = i.to_string();
            log.push(op("write-file", Some(&path)));
        }
        let last = op("write-file", Some(&(IoLog::CAP - 1).to_string()));
        // Merged into the last entry kept: no new entry.
        log.push(last.clone());
        log.push(op("print", None));
        log.push(last.clone());
        log.push(op("print", None));
        assert_eq!(log.len(), IoLog::CAP as u64 + 4);
        let (all, dropped) = log.since(0);
        assert_eq!((all.len(), dropped), (IoLog::CAP, 3));
        assert_eq!(all[IoLog::CAP - 1], counted(last.clone(), 2));
        let mark = IoLog::CAP as u64 - 1;
        assert_eq!(log.since(mark), (vec![counted(last, 2)], 3));
        assert_eq!(log.since(log.len() - 1), (vec![], 1));
    }
}

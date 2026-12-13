//! Snapshots of a paused session (D2b A7, B4): its machine, its hook and its output, which a
//! rewind continues from on a new session thread.

use std::collections::HashMap;
use std::sync::Arc;

use alang_lower::{BlockId, Program, Var};
use alang_syntax::Diagnostic;

use super::hook::{Breaks, Point, Reported};
use super::{Args, BreakHit, Edits, Maps, Mode, Stop};
use crate::machine::{CapturedIo, Machine};
use crate::state::MachineState;
use crate::tasks::{State, TaskId};

/// A paused session's whole state (D2b A7, B4): what `Session::rewind` continues from. `Send`
/// and `Sync`: the front end keeps it, shares it with forks, and rewinds to it any number of
/// times (each rewind and fork clones it).
#[derive(Clone)]
pub struct Snapshot {
    /// The program and its source maps the run had when it was taken. A resumed thread runs
    /// and reports with the program it is given (D2c B10), which extends this one.
    pub(crate) prog: Arc<Program>,
    pub(crate) maps: Arc<Maps>,
    /// The program its session started with (`Edits::base`): a fork of it checks (debug
    /// builds) that the edits it runs extend it (D2c B10).
    pub(crate) base: Arc<Program>,
    /// Its session's lineage (`Session::lineage`, D2c B10): whose snapshot it is, which a
    /// rewind checks. 0, no session's, until the session sets it.
    pub(crate) lineage: u64,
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

// The front end keeps snapshots and hands them to the threads that rewind to them; a fork
// reads one (an `Arc<Snapshot>`, `Snapshots`) while its session runs (B14).
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Snapshot>();
};

impl std::fmt::Debug for Snapshot {
    /// Its stop and listing figures; the state it holds is not printed.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Snapshot")
            .field("stop", &self.stop)
            .field("steps", &self.steps)
            .field("tasks", &self.tasks)
            .field("bytes", &self.bytes)
            .field("io_mark", &self.io_mark)
            .finish_non_exhaustive()
    }
}

impl Snapshot {
    /// A snapshot of `m`, paused at `stop` (made by breakpoint `hit`) with `hook` and the
    /// output `out`; its listing figures (B4, B6) are read from them. Taken only at a pause
    /// at the `drive` loop's boundary (B1): never inside a nested call or while frames move
    /// (`Machine::save`). Its base is `prog`, and it has no lineage, until the session sets
    /// them (`Session::snapshot`).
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
            base: prog.clone(),
            prog,
            maps,
            machine,
            hook,
            out,
            stop,
            hit,
            lineage: 0,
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

    /// No edits on the program the snapshot was taken in: what a fork of a session that
    /// never redefined anything runs. (D2c T6: front ends pass the parent's edits instead.)
    pub fn unedited(&self) -> Edits {
        Edits::new(self.prog.clone(), self.maps.clone())
    }
}

/// A session's snapshots by name (D2b A7, B6, B12), as the front end keeps them: at most
/// `max` of them and about `max_bytes` in all (`Snapshot::bytes`). Over a cap, `add` refuses;
/// nothing is evicted.
pub struct Snapshots {
    /// Oldest first.
    list: Vec<(String, Arc<Snapshot>)>,
    /// The number the next default name (`s1`, `s2`, …) tries.
    next: u32,
    /// The most snapshots it holds.
    max: usize,
    /// The most bytes its snapshots hold in all (`Snapshot::bytes`).
    max_bytes: usize,
}

impl Default for Snapshots {
    fn default() -> Snapshots {
        Snapshots::new()
    }
}

/// The hint of `debug.snapshot_cap`.
const DROP_ONE: &str = "drop one with `debug_drop {session, snapshot}`";

/// `n` bytes, in MiB (rounded up) when there is at least one.
fn mib(n: usize) -> String {
    const MIB: usize = 1 << 20;
    if n >= MIB {
        format!("{} MiB", n.div_ceil(MIB))
    } else {
        format!("{n} bytes")
    }
}

impl Snapshots {
    /// The most snapshots a session holds (A7).
    pub const MAX: usize = 32;
    /// The most bytes a session's snapshots hold in all, estimated (A7).
    pub const MAX_BYTES: usize = 256 << 20;

    /// An empty registry with the caps `MAX` and `MAX_BYTES`.
    pub fn new() -> Snapshots {
        Snapshots::with_caps(Self::MAX, Self::MAX_BYTES)
    }

    /// An empty registry holding at most `max` snapshots and `max_bytes` (tests).
    pub fn with_caps(max: usize, max_bytes: usize) -> Snapshots {
        Snapshots {
            list: Vec::new(),
            next: 1,
            max,
            max_bytes,
        }
    }

    /// Whether a snapshot named `name` (by default: the next free name) could be added, not
    /// counting its bytes: `debug.snapshot_exists` for a name in use (checked first), and
    /// `debug.snapshot_cap` when the registry holds `max` snapshots already. A front end can ask
    /// before taking the snapshot; `add` asks again.
    pub fn can_add(&self, name: Option<&str>) -> Result<(), Vec<Diagnostic>> {
        if let Some(n) = name
            && self.position(n).is_some()
        {
            return Err(vec![
                Diagnostic::new(
                    "debug.snapshot_exists",
                    format!("this session already has a snapshot named `{n}`"),
                )
                .hint("drop it first with `debug_drop`, or pick another name"),
            ]);
        }
        if self.list.len() >= self.max {
            return Err(vec![
                Diagnostic::new(
                    "debug.snapshot_cap",
                    format!("this session holds {} snapshots, the most", self.max),
                )
                .hint(DROP_ONE),
            ]);
        }
        Ok(())
    }

    /// Keeps `snap` as `name`, or by default as the next of `s1`, `s2`, … not in use (the
    /// counter never goes back). `name` is not checked here (`valid_name`). Refused as
    /// `can_add` refuses, and with `debug.snapshot_cap` over the byte cap.
    pub fn add(
        &mut self,
        name: Option<String>,
        snap: Snapshot,
    ) -> Result<(String, Arc<Snapshot>), Vec<Diagnostic>> {
        self.can_add(name.as_deref())?;
        let total = self.list.iter().map(|(_, s)| s.bytes).sum::<usize>() + snap.bytes;
        if total > self.max_bytes {
            return Err(vec![
                Diagnostic::new(
                    "debug.snapshot_cap",
                    format!(
                        "this session would hold about {} of snapshots, more than {}",
                        mib(total),
                        mib(self.max_bytes)
                    ),
                )
                .hint(DROP_ONE),
            ]);
        }
        let name = match name {
            Some(n) => n,
            None => loop {
                let n = format!("s{}", self.next);
                self.next += 1;
                if self.position(&n).is_none() {
                    break n;
                }
            },
        };
        let snap = Arc::new(snap);
        self.list.push((name.clone(), snap.clone()));
        Ok((name, snap))
    }

    /// The snapshot named `name`; `debug.no_snapshot` if there is none.
    pub fn get(&self, name: &str) -> Result<Arc<Snapshot>, Vec<Diagnostic>> {
        match self.position(name) {
            Some(i) => Ok(self.list[i].1.clone()),
            None => {
                let hint = if self.list.is_empty() {
                    "this session has no snapshots: take one with `debug_snapshot`".to_string()
                } else {
                    format!("this session's snapshots: {}", self.names().join(", "))
                };
                Err(vec![
                    Diagnostic::new("debug.no_snapshot", format!("no snapshot named `{name}`"))
                        .hint(hint),
                ])
            }
        }
    }

    /// Whether `name` can name a snapshot (B12): 1–64 characters of ASCII letters, digits,
    /// `_`, `.` and `-`.
    pub fn valid_name(name: &str) -> bool {
        (1..=64).contains(&name.len())
            && name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
    }

    /// Drops the snapshot named `name`; whether there was one.
    pub fn drop(&mut self, name: &str) -> bool {
        match self.position(name) {
            Some(i) => {
                self.list.remove(i);
                true
            }
            None => false,
        }
    }

    /// The snapshots' names, oldest first.
    pub fn names(&self) -> Vec<String> {
        self.list.iter().map(|(n, _)| n.clone()).collect()
    }

    /// The snapshots with their names, oldest first.
    pub fn list(&self) -> impl Iterator<Item = (&str, &Snapshot)> {
        self.list.iter().map(|(n, s)| (n.as_str(), &**s))
    }

    /// There are none.
    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// Where the snapshot named `name` is in `list`.
    fn position(&self, name: &str) -> Option<usize> {
        self.list.iter().position(|(n, _)| n == name)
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

    /// How many operations were logged from `mark` on, kept or not: what `since` lists,
    /// counted without copying it.
    pub fn ops_since(&self, mark: u64) -> u64 {
        self.len.saturating_sub(mark)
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

    /// Snapshot names are 1–64 characters of letters, digits, `_`, `.` and `-` (B12).
    #[test]
    fn snapshot_names_are_checked() {
        for ok in ["s1", "before-loop", "a.b_c", &"x".repeat(64)] {
            assert!(Snapshots::valid_name(ok), "{ok}");
        }
        for bad in ["", "a b", "naïve", "x/y", &"x".repeat(65)] {
            assert!(!Snapshots::valid_name(bad), "{bad}");
        }
    }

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

    /// `ops_since` counts what `since` lists, merged and dropped operations too.
    #[test]
    fn ops_since_counts_what_since_lists() {
        let mut log = IoLog::default();
        for i in 0..IoLog::CAP + 3 {
            log.push(op("print", None));
            let path = i.to_string();
            log.push(op("write-file", Some(&path)));
        }
        for mark in [0, 1, 7, IoLog::CAP as u64, log.len() - 1, log.len()] {
            let (ops, dropped) = log.since(mark);
            let listed = ops.iter().map(|o| o.count).sum::<u64>() + dropped;
            assert_eq!(log.ops_since(mark), listed, "mark {mark}");
        }
        assert_eq!(log.ops_since(log.len() + 5), 0);
    }
}

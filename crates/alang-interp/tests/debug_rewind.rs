//! Snapshots and rewinding a paused debug session (debugger D2b, A7, A8, A12).
mod common;

use std::sync::Arc;

use alang_interp::debug::*;
use alang_interp::sandbox::Sandbox;
use alang_interp::{Config, FsPolicy, Halt, Inputs, NetPolicy, Obj};
use common::*;

const F: &str = "(def g (fn (n) (* n 2)))\n(def f (fn (x) (if (< x 2) (g x) (+ (g x) 1))))";

const BUMP: &str = "(def bump (fn (r n) (if (< n 1) (ref-get r) (let ((u (ref-set! (+ (ref-get r) 1) r))) (bump r (- n 1))))))\n\
                    (def run (fn (k) (let ((r (ref 0))) (bump r k))))";

/// Limits no test reaches, and the session's end checks that every object was released.
fn leak_checked() -> Opts {
    with_config(Config {
        check_leaks: true,
        ..long()
    })
}

/// `n` consecutive prints, merged into one io log entry (D2b B7).
fn print(n: u64) -> IoOp {
    IoOp {
        kind: IoKind::Console,
        op: "print",
        target: None,
        write: true,
        count: n,
    }
}

/// The breakpoint a stop reports, by id.
fn hit(r: &Report) -> Option<u32> {
    r.breakpoint.as_ref().map(|h| h.id)
}

/// snapshot → step → rewind → identical state: location, frames and locals, a Ref's
/// contents, and the output from there on (A12).
#[test]
fn rewinding_restores_the_whole_state() {
    within(|| {
        let (cb, mut s, _, e) = session_opts(
            "(def bump (fn (r) (let ((u (ref-set! (+ (ref-get r) 1) r))) (print \"x\"))))\n\
             (def run (fn (n) (let ((r (ref n))) (let ((a (bump r))) (let ((b (bump r))) (ref-get r))))))",
            "(run 10)",
            leak_checked(),
        );
        let mut r = s.step(Mode::Step).unwrap();
        while !at(&r).starts_with("in bump") {
            r = s.step(Mode::Step).unwrap();
        }
        let frames = s.frames().unwrap();
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ref-get r)").unwrap(), "10");
        let snap = s.snapshot().unwrap();
        assert_eq!(snap.stop(), &r.stop);
        assert!(snap.steps() > 0 && snap.tasks() == 1 && snap.bytes() > 0);
        let ended = s.step(Mode::Continue).unwrap();
        assert_eq!(at(&ended), "value 12");
        assert!(s.is_ended());
        let first = ended.stdout.clone();
        assert_eq!(first, "xx");
        let r = s.rewind(&snap).unwrap();
        assert!(!s.is_ended());
        assert_eq!(r.report.stop, snap.stop().clone());
        assert_eq!((r.report.stdout.as_str(), r.report.last), ("", false));
        // The two prints since the snapshot, merged (D2b B7).
        assert_eq!(r.io, vec![print(2)]);
        assert_eq!(s.frames().unwrap(), frames);
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ref-get r)").unwrap(), "10");
        let again = s.step(Mode::Continue).unwrap();
        assert_eq!(at(&again), "value 12");
        assert_eq!(again.stdout, first);
    });
}

/// A snapshot is kept: rewinding to it twice works, after the program ended too (A8).
#[test]
fn rewinding_twice_to_one_snapshot() {
    within(|| {
        let (_cb, mut s, _, _) = session_opts(F, "(+ (f 3) (f 4))", leak_checked());
        steps(&mut s, &[Mode::Step, Mode::Step, Mode::Step]);
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 16"]);
        s.rewind(&snap).unwrap();
        let frames = s.frames().unwrap();
        let first = steps(&mut s, &[Mode::Step, Mode::Next, Mode::Finish]);
        let r = s.rewind(&snap).unwrap();
        assert_eq!(r.report.stop, snap.stop().clone());
        assert_eq!(s.frames().unwrap(), frames);
        assert_eq!(
            steps(&mut s, &[Mode::Step, Mode::Next, Mode::Finish]),
            first
        );
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 16"]);
    });
}

/// A step after a rewind goes on from the snapshot's stop as the step after the snapshot did
/// (D2b B2 (a)): the marks already passed at its pc do not stop again.
#[test]
fn a_rewound_step_goes_on_past_the_snapshot_s_stop() {
    within(|| {
        let (_cb, mut s, _, _) = session_cb(F, "(f 5)");
        let mut r = s.step(Mode::Step).unwrap();
        while at(&r) != "in f: (< x 2)" {
            r = s.step(Mode::Step).unwrap();
        }
        let snap = s.snapshot().unwrap();
        let modes = [Mode::Step, Mode::Step, Mode::Step, Mode::Step];
        let first = steps(&mut s, &modes);
        assert_eq!(first[0], "in f: (+ (g x) 1)");
        assert_eq!(first[3], "value 11");
        s.rewind(&snap).unwrap();
        assert_eq!(steps(&mut s, &modes), first);
    });
}

/// A snapshot at a breakpoint's stop keeps what the breakpoint consulted there (D2b B2 (a),
/// `Breaks.last`): after a rewind, the breakpoint's other mark at that pc passes.
#[test]
fn a_rewind_to_a_breakpoint_s_stop_does_not_stop_there_again() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(F, "(f 5)");
        let g = member(&cb, "g");
        let map = cb.source_map(&g.0, g.1).unwrap();
        let both = BreakSpec {
            at: BreakAt::Nodes(vec![
                map.nodes_at("g/body/fn-body")[0],
                map.nodes_at("g/body/fn-body/arg[0]")[0],
            ]),
            ..brk(&cb, 1, "g/body/fn-body")
        };
        s.set_breaks(vec![both]).unwrap();
        let r = s.step(Mode::Continue).unwrap();
        assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
        // Reported as the step reported it: labelled with the breakpoint.
        let r = s.rewind(&snap).unwrap();
        assert_eq!(
            (at(&r.report).as_str(), hit(&r.report)),
            ("in g: (* n 2)", Some(1))
        );
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
        // A breakpoint removed since labels nothing.
        s.rewind(&snap).unwrap();
        s.set_breaks(vec![]).unwrap();
        let r = s.rewind(&snap).unwrap();
        assert_eq!(
            (at(&r.report).as_str(), hit(&r.report)),
            ("in g: (* n 2)", None)
        );
    });
}

/// Breakpoints set after the snapshot apply in the rewound run, also those set while the
/// session had ended (D2b B5, B13): `set_breaks` then says `Ended` but keeps them.
#[test]
fn breakpoints_set_after_the_snapshot_apply_after_a_rewind() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(F, "(+ (f 3) (f 4))");
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 16"]);
        assert_eq!(s.set_breaks(vec![brk(&cb, 1, "g")]), Err(DebugError::Ended));
        s.rewind(&snap).unwrap();
        let r = s.step(Mode::Continue).unwrap();
        assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
    });
}

/// A snapshot of another session's program is refused (`debug.no_snapshot`).
#[test]
fn a_snapshot_of_another_program_is_refused() {
    within(|| {
        let (mut s, _) = session(F, "(f 5)");
        let (mut other, _) = session(F, "(f 5)");
        let snap = other.snapshot().unwrap();
        match s.rewind(&snap) {
            Err(DebugError::Diagnostics(ds)) => {
                assert_eq!(ds[0].code, "debug.no_snapshot");
                assert!(
                    ds[0].hint.as_deref().unwrap_or("").contains("fork"),
                    "{ds:?}"
                );
            }
            r => panic!("{r:?}"),
        }
        // The session is as it was.
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
    });
}

/// Breakpoints and watches are session state the snapshot holds (D2a B10): after a rewind
/// a watch set after the snapshot is gone, one set before is back with its id, and the
/// breakpoint the snapshot was paused at does not stop again at once.
#[test]
fn rewinding_restores_watches_and_breakpoint_state() {
    within(|| {
        let (cb, mut s, _, e) = session_opts(BUMP, "(run 3)", leak_checked());
        s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
        let r = s.step(Mode::Continue).unwrap();
        assert_eq!(hit(&r), Some(1));
        let w = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
        assert_eq!(w.id, 1);
        let snap = s.snapshot().unwrap();
        let stop = at(&r);
        assert_eq!(
            at(&s.step(Mode::Continue).unwrap()),
            "watch 1 0 -> 1 in bump: (ref-set! (+ (ref-get r) 1) r)"
        );
        let w2 = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
        assert_eq!(w2.id, 2);
        let r = s.rewind(&snap).unwrap();
        assert_eq!((at(&r.report), hit(&r.report)), (stop, Some(1)));
        let ws = s.watches().unwrap();
        assert_eq!(ws.len(), 1);
        assert_eq!((ws[0].id, ws[0].value.as_str()), (1, "(ref 0)"));
        // Not the breakpoint again where the snapshot was paused: the write comes first.
        let r = s.step(Mode::Continue).unwrap();
        assert_eq!(
            at(&r),
            "watch 1 0 -> 1 in bump: (ref-set! (+ (ref-get r) 1) r)"
        );
        // The watch ids go on from the snapshot's.
        assert_eq!(watch_at(&cb, &e, &mut s, 0, "r", None).unwrap().id, 2);
        s.set_breaks(vec![]).unwrap();
        s.unwatch(1).unwrap();
        s.unwatch(2).unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
    });
}

/// A snapshot at a watch stop (made in `after`) resumes from the top of the next step (D2b
/// B2 (b)): the same stops follow.
#[test]
fn a_snapshot_at_a_watch_stop_resumes() {
    within(|| {
        let (cb, mut s, _, e) = session_opts(BUMP, "(run 3)", leak_checked());
        s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
        s.step(Mode::Continue).unwrap();
        s.set_breaks(vec![]).unwrap();
        watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
        let r = s.step(Mode::Continue).unwrap();
        assert!(matches!(r.stop, Stop::Watched { .. }), "{r:?}");
        let snap = s.snapshot().unwrap();
        let modes = [Mode::Step, Mode::Continue, Mode::Next, Mode::Continue];
        let first = steps(&mut s, &modes);
        assert_eq!(
            first[1],
            "watch 1 1 -> 2 in bump: (ref-set! (+ (ref-get r) 1) r)"
        );
        let r = s.rewind(&snap).unwrap();
        assert_eq!(r.report.stop, snap.stop().clone());
        assert_eq!(steps(&mut s, &modes), first);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
    });
}

/// A snapshot at `finish`'s `Returned` stop (made in `after`) resumes (D2b B2 (b)): the
/// finish check it skips had nothing left to do.
#[test]
fn a_snapshot_at_a_returned_stop_resumes() {
    within(|| {
        let (_cb, mut s, _, _) = session_cb(F, "(+ (f 3) (f 4))");
        let mut r = s.step(Mode::Step).unwrap();
        while !at(&r).starts_with("in g") {
            r = s.step(Mode::Step).unwrap();
        }
        let r = s.step(Mode::Finish).unwrap();
        assert!(at(&r).starts_with("returned 6 in f"), "{}", at(&r));
        let frames = s.frames().unwrap();
        let snap = s.snapshot().unwrap();
        let modes = [Mode::Step, Mode::Step, Mode::Step];
        let first = steps(&mut s, &modes);
        assert_eq!(first[0], "in expr: (f 4)");
        s.rewind(&snap).unwrap();
        assert_eq!(s.frames().unwrap(), frames);
        assert_eq!(steps(&mut s, &modes), first);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 16"]);
    });
}

/// A fault stop can't be snapshotted (B1).
#[test]
fn a_fault_stop_refuses_a_snapshot() {
    within(|| {
        let (mut s, _) = session("", "(+ 1 (/ 1 0))");
        let r = s.step(Mode::Continue).unwrap();
        assert!(matches!(r.stop, Stop::Fault { .. }));
        match s.snapshot() {
            Err(DebugError::Diagnostics(ds)) => {
                assert_eq!(ds[0].code, "debug.snapshot_here");
                assert!(ds[0].hint.is_some(), "{ds:?}");
            }
            Err(other) => panic!("{other:?}"),
            Ok(_) => panic!("a fault stop was snapshotted"),
        }
    });
}

/// An ended session has nothing to snapshot (B1).
#[test]
fn an_ended_session_refuses_a_snapshot() {
    within(|| {
        let (mut s, _) = session("", "(+ 1 2)");
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
        assert!(matches!(s.snapshot(), Err(DebugError::Ended)));
    });
}

/// A session paused at its final fault (inspect-only, its thread still paused) rewinds (D2b
/// B5: the final pause serves `Rewind`), and runs to the same fault again.
#[test]
fn a_final_fault_rewinds() {
    within(|| {
        let (mut s, _) = session("", "(+ 1 (/ 1 0))");
        let snap = s.snapshot().unwrap();
        let fault = s.step(Mode::Continue).unwrap();
        assert!(
            matches!(fault.stop, Stop::Fault { last: true, .. }),
            "{fault:?}"
        );
        // Inspect-only, its thread still paused: the rewind ends that pause.
        assert!(!fault.last && !s.is_ended());
        assert!(s.frames().is_ok());
        let r = s.rewind(&snap).unwrap();
        assert_eq!(r.report.stop, snap.stop().clone());
        let again = s.step(Mode::Continue).unwrap();
        assert_eq!(again.stop, fault.stop);
    });
}

/// Multi-task: the interleaving after a rewind is the one after the snapshot (A12).
#[test]
fn a_multi_task_snapshot_schedules_the_same_after_a_rewind() {
    within(|| {
        let defs = "(def say (fn (c n) (if (< n 1) unit (let ((u (print c))) (say c (- n 1))))))\n\
                    (def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (say \"a\" 6)) s)) \
                    (b (spawn (fn () (say \"b\" 6)) s))) (let ((x (await a)) (y (await b))) unit))))))";
        let (_cb, mut s, _, _) = session_cb(defs, "(go unit)");
        let mut out = String::new();
        let snap = loop {
            let r = s.step(Mode::Step).unwrap();
            assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
            out.push_str(&r.stdout);
            if out.contains('a') && out.contains('b') {
                let snap = s.snapshot().unwrap();
                assert!(snap.tasks() >= 3, "{}", snap.tasks());
                break snap;
            }
        };
        let first = s.step(Mode::Continue).unwrap();
        assert_eq!(at(&first), "value unit");
        assert!(first.stdout.contains('a') && first.stdout.contains('b'));
        s.rewind(&snap).unwrap();
        let again = s.step(Mode::Continue).unwrap();
        assert_eq!((at(&again), again.stdout), (at(&first), first.stdout));
    });
}

/// The arguments of a replay: three strings, built again by each call.
#[allow(
    clippy::result_large_err,
    reason = "`Args` returns a `Fault`, as replays do"
)]
fn three_strings() -> Args {
    Arc::new(|i: &mut Inputs| {
        let h = i.heap();
        Ok(["a", "bb", "ccc"]
            .map(|s| h.alloc(Obj::Str(s.into())))
            .to_vec())
    })
}

/// A replay's inputs: a snapshot in a replay session continues with the same inputs, taken
/// while they are applied or before they are built (D2b B3).
#[test]
fn a_replay_session_rewinds() {
    within(|| {
        let defs =
            "(def len3 (fn (a b c) (+ (string-length a) (+ (string-length b) (string-length c)))))";
        for hold in [true, false] {
            let (_cb, mut s, first, _) = session_applied(
                codebase(defs),
                "len3",
                leak_checked(),
                Some(three_strings()),
                hold,
            );
            assert!(matches!(first.stop, Stop::Paused(_)), "{first:?}");
            let snap = s.snapshot().unwrap();
            let frames = s.frames().unwrap();
            assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 6"], "hold {hold}");
            s.rewind(&snap).unwrap();
            assert_eq!(s.frames().unwrap(), frames);
            assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 6"], "hold {hold}");
        }
    });
}

/// Rewinding past a print and a file write marks the session diverged and lists both, the
/// write named with its path as given (A8, A12). A write the sandbox refused was not done, so
/// it is not listed. The session stays diverged after a later rewind with no io since.
#[test]
fn rewinding_past_io_diverges_and_lists_it() {
    within(|| {
        let dir = tempfile::TempDir::new().unwrap();
        let outside = tempfile::TempDir::new().unwrap();
        let p = dir.path().join("out.txt").to_str().unwrap().to_string();
        let q = outside.path().join("no.txt").to_str().unwrap().to_string();
        let sandbox = Sandbox::new(dir.path(), dir.path(), &[]).unwrap();
        let config = Config {
            fs: FsPolicy::Confined(Arc::new(sandbox)),
            ..long()
        };
        let (_, mut s, _, _) = session_opts(
            "",
            &format!(
                "(let ((u (print \"hi\"))) (let ((v (write-file \"x\" \"{q}\"))) (write-file \"x\" \"{p}\")))"
            ),
            with_config(config),
        );
        let snap = s.snapshot().unwrap();
        assert!(!s.diverged());
        assert!(s.step(Mode::Continue).unwrap().last);
        assert_eq!(std::fs::read_to_string(&p).unwrap(), "x");
        let r = s.rewind(&snap).unwrap();
        assert!(s.diverged());
        let ops: Vec<_> =
            r.io.iter()
                .map(|o| (o.kind, o.op, o.target.clone(), o.write, o.count))
                .collect();
        assert_eq!(
            ops,
            vec![
                (IoKind::Console, "print", None, true, 1),
                (IoKind::File, "write-file", Some(p.clone()), true, 1),
            ]
        );
        assert_eq!(r.io_dropped, 0);
        assert_eq!(s.io_log().lock().unwrap().len(), 2);
        // Sticky: a rewind with no io since does not undo it.
        let here = s.snapshot().unwrap();
        let r = s.rewind(&here).unwrap();
        assert!(r.io.is_empty());
        assert!(s.diverged());
    });
}

/// No io since the snapshot: a rewind does not diverge the session.
#[test]
fn a_rewind_without_io_does_not_diverge() {
    within(|| {
        let (_, mut s, _, _) = session_cb(F, "(+ (f 3) (f 4))");
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 16"]);
        let r = s.rewind(&snap).unwrap();
        assert_eq!((r.io.len(), r.io_dropped), (0, 0));
        assert!(!s.diverged());
    });
}

/// Consecutive prints merge into one entry with a count; a snapshot taken between two of them
/// counts only those after it (D2b B7).
#[test]
fn consecutive_prints_merge_with_a_count() {
    within(|| {
        let (_, mut s, _, _) = session_cb(
            "",
            "(let ((a (print \"a\"))) (let ((b (println \"b\"))) (let ((c (print \"c\"))) 0)))",
        );
        let mut out = String::new();
        while out.is_empty() {
            out += &s.step(Mode::Step).unwrap().stdout;
        }
        assert_eq!(out, "a");
        let snap = s.snapshot().unwrap();
        assert_eq!(snap.io_mark(), 1);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 0"]);
        let log = s.io_log();
        assert_eq!(log.lock().unwrap().since(0), (vec![print(3)], 0));
        let r = s.rewind(&snap).unwrap();
        assert_eq!(r.io, vec![print(2)]);
        assert!(s.diverged());
    });
}

/// Network io is logged with its target: a listen with the address it was given, reading the
/// listener's address is not io (D2b B7).
#[test]
fn network_io_is_logged_with_its_target() {
    within(|| {
        let config = Config {
            net: NetPolicy::Loopback,
            ..long()
        };
        let (_, mut s, _, _) = session_opts(
            "",
            "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (let ((a (listener-addr l))) (let ((u (listener-close l))) 1))) ((Err e) 0))",
            with_config(config),
        );
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 1"]);
        let r = s.rewind(&snap).unwrap();
        let ops: Vec<_> =
            r.io.iter()
                .map(|o| (o.kind, o.op, o.target.as_deref(), o.write))
                .collect();
        assert_eq!(
            ops[0],
            (IoKind::Network, "tcp-listen", Some("127.0.0.1:0"), true)
        );
        assert_eq!(ops[1].1, "listener-close");
        assert_eq!(ops.len(), 2);
    });
}

/// A loopback exchange logs each completed socket operation once, parked or not: accept with
/// the listener's address, read and write with the peer's, and the closes with theirs. A
/// connect the network policy refused did nothing and is not logged (D2b B7).
#[test]
fn socket_operations_are_logged_once_each() {
    within(|| {
        let config = Config {
            net: NetPolicy::Loopback,
            ..long()
        };
        let defs = "(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))\n\
                    (def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))";
        // The spawned client connects and writes while the entry task accepts and reads.
        let expr = "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) \
                    (t (spawn (fn () (let ((c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) \
                    (w (ok (tcp-write #x\"6869\" c)))) c)) s)) \
                    (k (ok (tcp-accept l))) (b (ok (tcp-read 16 k))) (c (await t)) \
                    (refused (tcp-connect \"8.8.8.8\" 80)) \
                    (x (tcp-close c)) (y (tcp-close k)) (z (listener-close l))) (bytes-length b))))";
        let (_, mut s, _, _) = session_opts(defs, expr, with_config(config));
        let snap = s.snapshot().unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
        let r = s.rewind(&snap).unwrap();
        let ops: Vec<_> =
            r.io.iter()
                .map(|o| (o.op, o.target.clone().unwrap(), o.write, o.count))
                .collect();
        let one = |name: &str| {
            let found: Vec<_> = ops.iter().filter(|o| o.0 == name).collect();
            assert_eq!(found.len(), 1, "{name} in {ops:?}");
            assert_eq!(found[0].3, 1, "{name} in {ops:?}");
            found[0].clone()
        };
        let listen = one("tcp-listen");
        assert_eq!(listen.1, "127.0.0.1:0");
        let close_l = one("listener-close");
        let local = close_l.1.clone();
        assert!(
            local.starts_with("127.0.0.1:") && local != "127.0.0.1:0",
            "{local}"
        );
        assert_eq!(one("tcp-accept").1, local);
        assert_eq!(one("tcp-connect").1, format!("127.0.0.1:{}", &local[10..]));
        // The client writes to the listener's address; the server reads from the client's.
        let write = one("tcp-write");
        assert_eq!((write.1.as_str(), write.2), (local.as_str(), true));
        let read = one("tcp-read");
        assert!(
            read.1.starts_with("127.0.0.1:") && read.1 != local,
            "{read:?}"
        );
        assert!(!read.2);
        // The two closes: the client's (peer: the listener's address), the server's (the
        // client's address), in that order.
        let closes: Vec<_> = ops.iter().filter(|o| o.0 == "tcp-close").collect();
        assert_eq!(closes.len(), 2, "{ops:?}");
        assert_eq!(
            (closes[0].1.as_str(), closes[1].1.as_str()),
            (local.as_str(), read.1.as_str())
        );
        assert!(!ops.iter().any(|o| o.1.contains("8.8.8.8")), "{ops:?}");
    });
}

/// `ok` and `port-of` for the socket tests: a listener's port, panicking on an error.
const NET: &str = "(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))\n\
                   (def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))";

/// Loopback networking, limits no test reaches.
fn loopback() -> Opts {
    with_config(Config {
        net: NetPolicy::Loopback,
        ..long()
    })
}

/// Steps until the session is paused at `text` in the expression.
fn step_to(s: &mut Session, text: &str) {
    let want = format!("in expr: {text}");
    let mut r = s.step(Mode::Step).unwrap();
    while at(&r) != want {
        assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
        r = s.step(Mode::Step).unwrap();
    }
}

/// A listener closed after the snapshot is gone after a rewind: its next use faults with
/// `debug.socket_gone` (A9, B8), and the fault says rewinding can't reopen it.
#[test]
fn a_socket_closed_after_the_snapshot_is_gone() {
    within(|| {
        let (_, mut s, _, _) = session_opts(
            NET,
            "(let ((l (ok (tcp-listen \"127.0.0.1\" 0)))) (let ((m (ok (tcp-listen \"127.0.0.1\" 0)))) \
             (let ((u (listener-close l))) (let ((p (port-of m))) (port-of l)))))",
            loopback(),
        );
        step_to(&mut s, "(listener-close l)");
        let snap = s.snapshot().unwrap();
        // Past the close, the thread still paused: its socket table goes to the rewound run.
        step_to(&mut s, "(port-of m)");
        s.rewind(&snap).unwrap();
        let r = s.step(Mode::Continue).unwrap();
        match &r.stop {
            Stop::Fault { code, message, .. } => {
                assert_eq!(code, "debug.socket_gone");
                assert!(message.contains("open a new one"), "{message}");
            }
            _ => panic!("{r:?}"),
        }
        assert_eq!(
            at(&r),
            "fault debug.socket_gone in expr: (listener-close l)"
        );
    });
}

/// A listener open both at the snapshot and at the rewind is the same socket after it (A9):
/// it keeps working, with the port it had. Rewound once the run has ended, it is gone. (`m`
/// is used again at the end: a listener the program no longer refers to is freed, and
/// closed, at its last use.)
#[test]
fn a_socket_open_at_the_rewind_keeps_working() {
    within(|| {
        let (_, mut s, _, _) = session_opts(
            NET,
            "(let ((l (ok (tcp-listen \"127.0.0.1\" 0)))) (let ((m (ok (tcp-listen \"127.0.0.1\" 0)))) \
             (let ((p (port-of m))) (let ((q (port-of l))) (let ((r (port-of m))) p)))))",
            loopback(),
        );
        step_to(&mut s, "(port-of m)");
        let snap = s.snapshot().unwrap();
        step_to(&mut s, "(port-of l)");
        let frames = s.frames().unwrap();
        let locals = &frames[0].frames[0].locals;
        let port = locals.iter().find(|(n, _)| n == "p").unwrap().1.clone();
        assert_ne!(port, "0");
        s.rewind(&snap).unwrap();
        assert_eq!(steps(&mut s, &[Mode::Continue]), [format!("value {port}")]);
        // Rewound once the run has ended: its sockets closed with it, so both are gone.
        assert!(s.is_ended());
        s.rewind(&snap).unwrap();
        assert_eq!(
            steps(&mut s, &[Mode::Continue]),
            ["fault debug.socket_gone in port-of: (listener-addr l)"]
        );
    });
}

/// Steps until the session is paused at a location starting with `prefix`.
fn step_until(s: &mut Session, prefix: &str) -> Report {
    let mut r = s.step(Mode::Step).unwrap();
    while !at(&r).starts_with(prefix) {
        assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
        r = s.step(Mode::Step).unwrap();
    }
    r
}

/// The diagnostics a refused call gave.
fn refused<T: std::fmt::Debug>(r: Result<T, DebugError>) -> Vec<alang_syntax::Diagnostic> {
    match r {
        Err(DebugError::Diagnostics(ds)) => ds,
        r => panic!("{r:?}"),
    }
}

/// A fork with an override runs to a different outcome; the parent is unaffected (A10, A12).
/// The fork starts at the snapshot's stop, with an io log of its own.
#[test]
fn a_fork_with_an_override_differs_and_the_parent_does_not() {
    within(|| {
        let (cb, mut s, _, e) = session_cb("(def f (fn (x) (* x 2)))", "(f 5)");
        let r = step_until(&mut s, "in f");
        let snap = s.snapshot().unwrap();
        let (mut fork, fr) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        assert_eq!(fr.stop, r.stop);
        assert!(!fork.is_ended() && fork.io_log().lock().unwrap().is_empty());
        assert_eq!(set_local(&cb, &e, &mut fork, "x", "(* 8 5)").unwrap(), "40");
        assert_eq!(eval_at(&cb, &e, &mut fork, 0, "x").unwrap(), "40");
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "5");
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 80"]);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 10"]);
        // A fork of the parent's snapshot again starts from the snapshot, not the override.
        let (mut again, _) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        assert_eq!(steps(&mut again, &[Mode::Continue]), ["value 10"]);
    });
}

/// An override of a heap value releases the value the frame held, and the new one is released
/// as the run goes on: the fork's run ends with nothing alive (leaks checked).
#[test]
fn an_override_of_a_heap_value_leaks_nothing() {
    within(|| {
        let (cb, mut s, _, e) = session_opts(
            "(def g (fn (s) (string-length (string-append s \"!\"))))",
            "(g (string-append \"ab\" \"c\"))",
            leak_checked(),
        );
        step_until(&mut s, "in g");
        let snap = s.snapshot().unwrap();
        let checked = Resume {
            config: Config {
                check_leaks: true,
                ..long()
            },
            ..resume_opts()
        };
        let (mut fork, _) = Session::fork(&snap, checked, false, Arc::default(), s.edits());
        let v = set_local(&cb, &e, &mut fork, "s", "(string-append s \"defg\")").unwrap();
        assert_eq!(v, "\"abcdefg\"");
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 8"]);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 4"]);
    });
}

/// Overrides are simultaneous (B10): each sees the frame as it was, so `{a: "x", b: a}` sets
/// `b` to the old `a`; when one probe fails, none is set and the values already computed are
/// released (leaks checked).
#[test]
fn overrides_are_simultaneous_and_all_or_nothing() {
    within(|| {
        let (cb, mut s, _, e) = session_opts(
            "(def h (fn (a b) (string-append a b)))",
            "(h (string-append \"a\" \"b\") (string-append \"c\" \"d\"))",
            leak_checked(),
        );
        step_until(&mut s, "in h");
        let snap = s.snapshot().unwrap();
        let checked = || Resume {
            config: Config {
                check_leaks: true,
                ..long()
            },
            ..resume_opts()
        };
        let (mut fork, _) = Session::fork(&snap, checked(), false, Arc::default(), s.edits());
        let shown = set_locals(
            &cb,
            &e,
            &mut fork,
            &[("a", "\"x\""), ("b", "a")],
            Halt::new(),
        );
        assert_eq!(shown.unwrap(), ["\"x\"", "\"ab\""]);
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value \"xab\""]);

        let (mut fork, _) = Session::fork(&snap, checked(), false, Arc::default(), s.edits());
        let ds = refused(set_locals(
            &cb,
            &e,
            &mut fork,
            &[
                ("a", "(string-append a \"z\")"),
                ("b", "(if (< (/ 1 0) 1) a b)"),
            ],
            Halt::new(),
        ));
        assert_eq!(ds[0].code, "eval.div_by_zero", "{ds:?}");
        // A refused name sets nothing either.
        let ds = refused(set_locals(
            &cb,
            &e,
            &mut fork,
            &[("a", "\"q\""), ("nope", "a")],
            Halt::new(),
        ));
        assert_eq!(ds[0].code, "debug.set_local", "{ds:?}");
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value \"abcd\""]);
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value \"abcd\""]);
    });
}

/// An override must have exactly the local's type (A10, B10): another type is
/// `debug.set_type`, naming both; the expression's own errors come back as they are; an
/// unknown local, or one the frame no longer uses, is `debug.set_local`.
#[test]
fn a_wrong_typed_override_is_refused() {
    within(|| {
        let (cb, mut s, _, e) = session_cb("(def f (fn (x) (let ((y (* x 2))) (+ y 1))))", "(f 5)");
        step_until(&mut s, "in f");
        let snap = s.snapshot().unwrap();
        let (mut fork, _) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        let ds = refused(set_local(&cb, &e, &mut fork, "x", "\"a\""));
        assert_eq!(ds[0].code, "debug.set_type");
        assert!(
            ds[0].message.contains("Int") && ds[0].message.contains("String"),
            "{ds:?}"
        );
        assert!(ds[0].hint.is_some());
        let ds = refused(set_local(&cb, &e, &mut fork, "x", "(+ nope 1)"));
        assert!(!ds[0].code.starts_with("debug.set"), "{ds:?}");
        let ds = refused(set_local(&cb, &e, &mut fork, "w", "1"));
        assert_eq!(ds[0].code, "debug.set_local");
        assert!(ds[0].message.contains("x"), "lists the locals: {ds:?}");
        // Past the last use of `x`: setting it would change nothing.
        step_until(&mut fork, "in f: (+ y 1)");
        let ds = refused(set_local(&cb, &e, &mut fork, "x", "1"));
        assert_eq!(ds[0].code, "debug.set_local");
        assert!(
            ds[0].message.contains("no longer holds `x`")
                && ds[0].message.contains("not used after"),
            "{ds:?}"
        );
        // Nothing was set.
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 11"]);
    });
}

/// A fork has no sockets (A9, B8): using one the parent opened faults with
/// `debug.socket_in_fork`; one the fork opens itself works. The parent's socket is untouched.
#[test]
fn a_socket_in_a_fork_faults() {
    within(|| {
        let (_, mut s, _, _) = session_opts(
            NET,
            "(let ((l (ok (tcp-listen \"127.0.0.1\" 0)))) \
             (let ((m (ok (tcp-listen \"127.0.0.1\" (- 1 1))))) (let ((q (port-of m))) (port-of l))))",
            loopback(),
        );
        step_to(&mut s, "(tcp-listen \"127.0.0.1\" (- 1 1))");
        let snap = s.snapshot().unwrap();
        let (mut fork, _) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        let r = fork.step(Mode::Continue).unwrap();
        match &r.stop {
            Stop::Fault { code, message, .. } => {
                assert_eq!(code, "debug.socket_in_fork");
                assert!(message.contains("open a new connection"), "{message}");
            }
            _ => panic!("{r:?}"),
        }
        assert_eq!(
            at(&r),
            "fault debug.socket_in_fork in port-of: (listener-addr l)"
        );
        // The fork's own listener worked: its log has the listen, and nothing of the parent's.
        let (ops, _) = fork.io_log().lock().unwrap().since(0);
        let ops: Vec<_> = ops.iter().map(|o| (o.op, o.target.as_deref())).collect();
        assert_eq!(ops, [("tcp-listen", Some("127.0.0.1:0"))]);
        let end = s.step(Mode::Continue).unwrap();
        assert!(
            matches!(&end.stop, Stop::Value(p) if p != "0"),
            "the parent's listener works: {end:?}"
        );
    });
}

/// A fork runs with the breakpoints its `Resume` gives (A10: the server's), not the parent's,
/// and inherits the parent's watches, which are machine state (A13 (e)).
#[test]
fn a_fork_has_its_breakpoints_and_the_parent_s_watches() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(BUMP, "(run 2)");
        s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
        s.step(Mode::Continue).unwrap();
        s.set_breaks(vec![]).unwrap();
        let w = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
        let snap = s.snapshot().unwrap();
        let breaks = vec![brk(&cb, 7, "run")];
        let (mut fork, _) = Session::fork(
            &snap,
            Resume {
                breaks,
                ..resume_opts()
            },
            false,
            Arc::default(),
            s.edits(),
        );
        assert_eq!(fork.watches().unwrap(), vec![w.clone()]);
        let r = fork.step(Mode::Continue).unwrap();
        assert_eq!(
            at(&r),
            "watch 1 0 -> 1 in bump: (ref-set! (+ (ref-get r) 1) r)"
        );
        fork.unwatch(1).unwrap();
        // The parent's breakpoint on `bump` is not the fork's: only the fork's own on `run`
        // could stop it, and `run` is not entered again.
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 2"]);
        // A fork's breakpoints hit.
        let (mut fork, _) = Session::fork(
            &snap,
            Resume {
                breaks: vec![brk(&cb, 9, "bump")],
                ..resume_opts()
            },
            false,
            Arc::default(),
            s.edits(),
        );
        fork.unwatch(1).unwrap();
        let r = fork.step(Mode::Continue).unwrap();
        assert_eq!(
            (at(&r).as_str(), hit(&r)),
            ("in bump: (if (< n 1) (ref-get r) …)", Some(9))
        );
        // The parent still has its watch.
        assert_eq!(s.watches().unwrap(), vec![w]);
    });
}

/// The registry's caps refuse (A7, B6): the 33rd snapshot, and one over the byte budget;
/// dropping one makes room. Default names are s1, s2, … skipping names in use; a taken name
/// is refused, and so is an unknown one (B12).
#[test]
fn the_snapshot_caps_refuse() {
    within(|| {
        let (mut s, _) = session(F, "(f 5)");
        let snap = s.snapshot().unwrap();
        let mut reg = Snapshots::new();
        assert!(reg.is_empty());
        assert_eq!(reg.add(Some("s2".into()), snap.clone()).unwrap().0, "s2");
        for i in 0..31 {
            reg.add(None, snap.clone())
                .unwrap_or_else(|d| panic!("{i}: {d:?}"));
        }
        let names = reg.names();
        assert_eq!(names.len(), 32);
        assert_eq!((names[1].as_str(), names[2].as_str()), ("s1", "s3"));
        assert_eq!(names[31], "s32");
        let ds = reg.add(None, snap.clone()).unwrap_err();
        assert_eq!(ds[0].code, "debug.snapshot_cap");
        assert!(ds[0].message.contains("32"), "{ds:?}");
        assert!(ds[0].hint.as_deref().unwrap().contains("debug_drop"));
        assert!(reg.drop("s5"));
        assert!(!reg.drop("s5"));
        assert_eq!(reg.add(None, snap.clone()).unwrap().0, "s33");
        let ds = reg.add(Some("s7".into()), snap.clone()).unwrap_err();
        assert_eq!(ds[0].code, "debug.snapshot_exists");
        let ds = reg.get("nope").unwrap_err();
        assert_eq!(ds[0].code, "debug.no_snapshot");
        assert!(ds[0].hint.as_deref().unwrap().contains("s7"), "{ds:?}");
        assert_eq!(reg.get("s7").unwrap().stop(), snap.stop());
        assert_eq!(reg.list().count(), 32);
        // The byte cap: one snapshot of more than a byte is too much.
        let mut small = Snapshots::with_caps(32, 1);
        let ds = small.add(None, snap.clone()).unwrap_err();
        assert_eq!(ds[0].code, "debug.snapshot_cap");
        assert!(ds[0].message.contains("more than"), "{ds:?}");
        assert!(small.is_empty());
        let mut two = Snapshots::with_caps(32, snap.bytes() * 2);
        two.add(None, snap.clone()).unwrap();
        two.add(None, snap.clone()).unwrap();
        assert!(two.add(None, snap.clone()).is_err());
        assert!(two.drop("s1"));
        assert_eq!(two.add(None, snap).unwrap().0, "s3");
    });
}

/// An override that loops is stopped by its halt (`eval.cancelled`): the local keeps its
/// value and the fork steps on as before.
#[test]
fn a_looping_override_is_cancelled() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(
            "(def spin (fn (n) (spin n)))\n(def f (fn (x) (* x 2)))",
            "(f 5)",
        );
        step_until(&mut s, "in f");
        let snap = s.snapshot().unwrap();
        let unbounded = Resume {
            config: Config {
                max_steps: u64::MAX,
                ..long()
            },
            ..resume_opts()
        };
        let (mut fork, _) = Session::fork(&snap, unbounded, false, Arc::default(), s.edits());
        let halt = Halt::new();
        let stopper = {
            let halt = halt.clone();
            std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(200));
                halt.request();
            })
        };
        let ds = refused(set_local_with(&cb, &e, &mut fork, "x", "(spin 0)", halt));
        stopper.join().unwrap();
        assert_eq!(ds[0].code, "eval.cancelled", "{ds:?}");
        assert_eq!(eval_at(&cb, &e, &mut fork, 0, "x").unwrap(), "5");
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 10"]);
    });
}

/// A fork starts diverged when the front end says so (B9, B11: the parent did io since the
/// snapshot), and stays so after a rewind with no io in the fork.
#[test]
fn a_fork_can_start_diverged() {
    within(|| {
        let (mut s, _) = session(F, "(f 5)");
        let snap = s.snapshot().unwrap();
        let (mut fork, _) = Session::fork(&snap, resume_opts(), true, Arc::default(), s.edits());
        assert!(fork.diverged());
        let here = fork.snapshot().unwrap();
        assert!(fork.rewind(&here).unwrap().io.is_empty());
        assert!(fork.diverged());
        let (plain, _) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        assert!(!plain.diverged());
    });
}

/// A trailing `;` comment in an override comments out only itself: the probe still sees the
/// local (B10).
#[test]
fn an_override_may_end_in_a_comment() {
    within(|| {
        let (cb, mut s, _, e) = session_cb("(def f (fn (x) (* x 2)))", "(f 5)");
        step_until(&mut s, "in f");
        let snap = s.snapshot().unwrap();
        let (mut fork, _) = Session::fork(&snap, resume_opts(), false, Arc::default(), s.edits());
        assert_eq!(
            set_local(&cb, &e, &mut fork, "x", "7 ; seven").unwrap(),
            "7"
        );
        assert_eq!(steps(&mut fork, &[Mode::Continue]), ["value 14"]);
    });
}

/// More refusals (B10): a `letrec` member has no variable to set; an override with an effect
/// is `debug.eval_effect`; one that faults leaves the local as it was; at a final fault the
/// session can't be set (`Ended`).
#[test]
fn more_overrides_are_refused() {
    within(|| {
        let defs = "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) (> n 0) (od (- k 1))))) \
                    (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))";
        let (cb, mut s, _, e) = session_cb(defs, "(ev? 1)");
        s.set_breaks(vec![brk(&cb, 1, "ev?/body/fn-body/bind[1]/fn-body")])
            .unwrap();
        s.step(Mode::Continue).unwrap();
        let ds = refused(set_local(&cb, &e, &mut s, "ev", "od"));
        assert_eq!(ds[0].code, "debug.set_local");
        assert!(ds[0].message.contains("letrec"), "{ds:?}");

        let (cb, mut s, _, e) = session_cb("(def f (fn (x) (* x 2)))", "(f 5)");
        step_until(&mut s, "in f");
        let ds = refused(set_local(
            &cb,
            &e,
            &mut s,
            "x",
            "(let ((u (print \"x\"))) 1)",
        ));
        assert_eq!(ds[0].code, "debug.eval_effect", "{ds:?}");
        let ds = refused(set_local(&cb, &e, &mut s, "x", "(/ 1 0)"));
        assert_eq!(ds[0].code, "eval.div_by_zero", "{ds:?}");
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "5");
        assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 10"]);

        let (cb, mut s, _, e) = session_cb("(def f (fn (x) (/ x 0)))", "(f 5)");
        step_until(&mut s, "in f");
        let fault = s.step(Mode::Continue).unwrap();
        assert!(
            matches!(fault.stop, Stop::Fault { last: true, .. }),
            "{fault:?}"
        );
        assert!(!s.is_ended());
        let site = s.frame_site(None, 0).unwrap();
        let value = {
            let cx = cb.eval_context().unwrap();
            let req = SetRequest {
                site,
                local: "x".into(),
                expr: "1".into(),
                shapes: s.frame_shapes(site).unwrap(),
                prog: s.program().clone(),
                entry: Some(e.clone()),
            };
            let edits = s.edits();
            let at = edits.probe_at(site.member, (&e.0, &e.1));
            compile_set(
                &cb,
                &cx,
                at,
                &req,
                &Config::default(),
                &mut Default::default(),
            )
            .unwrap()
        };
        assert_eq!(
            s.set_local(site, "x".into(), value, Halt::new()),
            Err(DebugError::Ended)
        );
    });
}

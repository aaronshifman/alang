//! Paused debug sessions: start, step, next, finish and continue, breakpoints and frames
//! (debugger spec §3).
mod common;

use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::Codebase;
use common::*;

const F: &str = "(def f (fn (x) (if (< x 2) x (+ (f (- x 1)) 1))))";

#[test]
fn start_pauses_at_the_first_node() {
    let (_s, r) = session(F, "(f 2)");
    assert_eq!(at(&r), "in expr: (f 2)");
}

#[test]
fn step_visits_nodes_in_evaluation_order() {
    let (mut s, _) = session(F, "(f 2)");
    use Mode::Step;
    assert_eq!(
        steps(&mut s, &[Step, Step, Step, Step, Step, Step, Step, Step]),
        [
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))", // body mark (also the if)
            "in f: (< x 2)",
            "in f: (+ (f (- x 1)) 1)",
            "in f: (f (- x 1))",
            "in f: (- x 1)",
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))", // the recursive call's body
            "in f: (< x 2)",
            "value 2",
        ]
    );
}

#[test]
fn next_runs_calls_made_by_the_current_node() {
    let (mut s, _) = session(F, "(f 2)");
    use Mode::*;
    assert_eq!(
        steps(&mut s, &[Step, Next, Next, Next, Next, Next]),
        [
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))",
            "in f: (< x 2)",
            "in f: (+ (f (- x 1)) 1)",
            "in f: (f (- x 1))",
            "in f: (- x 1)",
            "value 2", // next over (f 1): its frame is deeper; then the rest of f has no stop
        ]
    );
}

#[test]
fn finish_reports_the_returned_value() {
    let (mut s, first) = session(F, "(+ (f 2) 10)");
    // Both entry applications begin at one pc: the outer first.
    assert_eq!(at(&first), "in expr: (+ (f 2) 10)");
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Finish]);
    assert_eq!(r[0], "in expr: (f 2)");
    assert_eq!(r[1], "in f: (if (< x 2) x (+ (f (- x 1)) 1))");
    assert_eq!(r[2], "returned 2 in expr: (f 2)");
    assert_eq!(steps(&mut s, &[Continue]), ["value 12"]);
}

#[test]
fn continue_runs_to_the_end_and_the_session_ends() {
    let (mut s, _) = session(F, "(f 3)");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

/// A finished run's value is shown as eval shows it, through canonical functions; a paused
/// frame's returned value stays the representation (L1 A7, Q2).
#[test]
fn the_final_value_is_shown_canonically_and_returned_values_raw() {
    let defs = "(data L (N) (C Int L))
(def ins (fn (x xs) (match xs ((N) (C x (N))) ((C y r) (if (<= x y) (C x xs) (C y (ins x r)))))))
(def sorted (fn (xs) (match xs ((N) (N)) ((C x r) (ins x (sorted r))))))
(def bag-of (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) (sorted xs)))))
(data Bag (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag L))";
    let (mut s, _) = session(defs, "(Pair (bag-of (C 2 (C 1 (N)))) 0)");
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Finish, Continue]);
    assert_eq!(
        r,
        [
            "in expr: (bag-of (C 2 (C 1 (N))))",
            "in bag-of: (Bag xs)",
            "returned (Bag (C 2 (C 1 (N)))) in expr: (bag-of (C 2 (C 1 (N))))",
            "value (Pair (bag-of (C 1 (C 2 (N)))) 0)"
        ]
    );
}

/// Showing the final value calls canonical functions, which can fault too: `self-eq` compares a
/// `D`, which calls `self-eq`, past the 64-deep limit. The run ends in that fault, as a final
/// stop located in the canonical function (L1 A7).
#[test]
fn a_fault_while_showing_the_final_value_is_a_final_fault_stop() {
    let defs = "(data D (canonical-via self-eq) (D Int))
(def self-eq (fn (d) (if (eq d (D 1)) 0 1)))";
    let (mut s, _) = session(defs, "(D 2)");
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault {
        code,
        message,
        location,
        last,
        ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(code, "eval.stack_overflow");
    assert!(
        message.contains("canonical functions run more than 64 deep"),
        "{message}"
    );
    assert!(
        location
            .as_ref()
            .is_some_and(|l| l.render().starts_with("in self-eq")),
        "{location:?}"
    );
    assert!(last);
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn a_fault_pauses_at_the_faulting_node_and_is_final_in_the_entry_task() {
    let (mut s, _) = session("(def d (fn (x) (/ 10 x)))", "(+ 0 (d 0))");
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault {
        code,
        location,
        backtrace,
        last,
        ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(code, "eval.div_by_zero");
    assert_eq!(location.as_ref().unwrap().render(), "in d: (/ 10 x)");
    assert_eq!(backtrace, &["in d: (/ 10 x)", "in expr: (d 0)"]);
    assert!(last);
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn output_comes_with_the_stop_that_follows_it() {
    let (mut s, _) = session(
        "(def p (fn (x) (let ((u (println \"a\"))) (+ x 1))))",
        "(p 1)",
    );
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(
        (r.stop.clone(), r.stdout.as_str()),
        (Stop::Value("2".into()), "a\n")
    );
}

#[test]
fn output_past_the_limit_says_it_was_truncated() {
    // `p` prints 3 bytes each call; the session keeps 4 bytes in all.
    let config = Config {
        max_stdout: 4,
        ..long()
    };
    let (cb, mut s, _, _) = session_opts(
        "(def p (fn (x) (let ((u (print \"abc\")) (v (eprint \"xyz\"))) x)))\n(def g (fn (n) n))",
        "(+ (p 1) (+ (g (p 2)) (p 3)))",
        with_config(config),
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.stdout, "abca\n…[output truncated: 2 more bytes]");
    assert_eq!(r.stderr, "xyzx\n…[output truncated: 2 more bytes]");
    // Later reports count only what was dropped since.
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.stop, Stop::Value("6".into()));
    assert_eq!(r.stdout, "\n…[output truncated: 3 more bytes]");
    assert_eq!(r.stderr, "\n…[output truncated: 3 more bytes]");
}

#[test]
fn an_ended_session_stops_its_thread() {
    let (mut s, _) = session(F, "(f 5)");
    s.end();
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

/// A fault in the entry that a catch-fault will catch is a first-chance stop, not the run's
/// end: stepping goes on, and the run ends with the caught value (N7a).
#[test]
fn a_caught_fault_in_the_entry_is_not_last() {
    let (mut s, _) = session(
        "(def d (fn (x) (/ 10 x)))",
        "(let ((r (catch-fault (fn () (d 0)))) (n (+ 1 2))) r)",
    );
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault { code, last, .. } = &r.stop else {
        panic!("{r:?}")
    };
    assert_eq!((code.as_str(), *last), ("eval.div_by_zero", false));
    let r = s.step(Mode::Step).unwrap();
    assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(
        r.stop,
        Stop::Value("(Err (Pair \"eval.div_by_zero\" \"division by zero\"))".into())
    );
}

#[test]
fn a_child_fault_that_ends_the_run_through_its_scope_is_reported_last() {
    let (mut s, _) = session(
        F,
        "(scope (fn (s) (let ((t (spawn (fn () (/ 1 0)) s))) (let ((u (sleep 50))) 5))))",
    );
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault { code, last, .. } = &r.stop else {
        panic!("{r:?}")
    };
    assert_eq!((code.as_str(), *last), ("eval.div_by_zero", false));
    // The owner, cancelled by its child's fault, unwinds out of the scope with that fault.
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault {
        code,
        location,
        last,
        ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(code, "eval.div_by_zero");
    assert_eq!(
        location.as_ref().unwrap().render(),
        "in expr: (/ 1 0) (task 1, spawned in `expr`)"
    );
    assert!(last);
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn a_fault_reraised_by_await_keeps_the_faulting_task() {
    let (mut s, _) = session(F, "(scope (fn (s) (await (spawn (fn () (/ 1 0)) s))))");
    let in_child = "in expr: (/ 1 0) (task 1, spawned in `expr`)";
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(at(&r), format!("fault eval.div_by_zero {in_child}"));
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault { location, last, .. } = &r.stop else {
        panic!("{r:?}")
    };
    assert!(*last, "re-raised in the entry task");
    assert_eq!(location.as_ref().unwrap().task, 1);
    assert_eq!(location.as_ref().unwrap().render(), in_child);
}

#[test]
fn an_idle_session_ends() {
    let config = Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    };
    let opts = Opts {
        config,
        idle: Duration::from_millis(100),
        ..Opts::default()
    };
    let (_, mut s, _, _) = session_opts(F, "(f 2)", opts);
    std::thread::sleep(Duration::from_millis(300));
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
    assert!(s.is_ended());
}

#[test]
fn time_spent_paused_does_not_count_against_the_deadline() {
    let config = Config {
        timeout: Duration::from_secs(1),
        ..Config::default()
    };
    let (_, mut s, first, _) = session_opts(
        "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))",
        "(count 20000 0)",
        with_config(config),
    );
    assert_eq!(at(&first), "in expr: (count 20000 0)");
    // Paused longer than the whole deadline; the loop crosses many deadline checks after.
    std::thread::sleep(Duration::from_millis(1500));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 20000"]);
}

#[test]
fn exit_ends_the_session() {
    let (mut s, _) = session(F, "(let ((u (f 1))) (exit 3))");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["exit 3"]);
    assert!(s.is_ended());
}

#[test]
fn finish_from_a_task_s_first_frame_reports_no_value_at_the_next_stop() {
    let (mut s, _) = session(
        F,
        "(scope (fn (s) (let ((t (spawn (fn () (f 1)) s))) (let ((v (await t))) (+ v 1)))))",
    );
    // Step into the spawned task.
    let mut seen = Vec::new();
    loop {
        let r = s.step(Mode::Step).unwrap();
        seen.push(at(&r));
        match &r.stop {
            Stop::Paused(l) if l.task == 1 => break,
            Stop::Paused(_) => assert!(seen.len() < 20, "{seen:?}"),
            _ => panic!("{seen:?}"),
        }
    }
    let r = s.step(Mode::Finish).unwrap();
    let Stop::Returned { value, location } = &r.stop else {
        panic!("{r:?}")
    };
    assert_eq!(value, &None);
    assert_eq!(location.task, 0, "{}", location.render());
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
}

#[test]
fn a_breakpoint_stops_on_every_entry() {
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (+ (g x) (g 1))))",
        "(f 5)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    use Mode::Continue;
    assert_eq!(
        steps(&mut s, &[Continue, Continue, Continue]),
        ["in g: (* n 2)", "in g: (* n 2)", "value 12"]
    );
}

#[test]
fn a_disabled_breakpoint_no_longer_stops() {
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (+ (g x) (g 1))))",
        "(f 5)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in g: (* n 2)"]);
    s.set_breaks(vec![]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 12"]);
}

#[test]
fn a_breakpoint_stops_on_tail_recursive_entries() {
    let (cb, mut s, _, _) = session_cb(
        "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))",
        "(count 2 0)",
    );
    s.set_breaks(vec![brk(&cb, 1, "count")]).unwrap();
    let body = "in count: (if (< n 1) acc …)";
    use Mode::Continue;
    assert_eq!(
        steps(&mut s, &[Continue, Continue, Continue, Continue]),
        [body, body, body, "value 2"]
    );
}

#[test]
fn a_breakpoint_on_a_constant_stops_in_its_initializer() {
    let (cb, mut s, _, _) = session_cb("(def k (+ 1 2))\n(def f (fn (x) (+ x k)))", "(f 1)");
    s.set_breaks(vec![brk(&cb, 1, "k")]).unwrap();
    assert_eq!(
        steps(&mut s, &[Mode::Continue, Mode::Continue]),
        ["in k: (+ 1 2)", "value 4"]
    );
}

#[test]
fn breakpoints_on_namespaced_and_library_members() {
    let (cb, mut s, _, _) = session_cb(
        "(namespace geo)\n(def area (fn (w h) (* w h)))",
        "(geo.area 2 3)",
    );
    s.set_breaks(vec![brk(&cb, 1, "geo.area")]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in geo.area: (* w h)"]);

    // A library member: pack a one-definition library, install it, and break on it.
    let lib = codebase("(namespace mylib)\n(def tri (fn (n) (* 3 n)))");
    let bundle = lib.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&bundle, None, "test").unwrap();
    let (cb, mut s, _, _) = session_in(cb, "(+ 0 (tri 2))", Opts::default());
    s.set_breaks(vec![brk(&cb, 1, "lib.mylib.tri")]).unwrap();
    assert_eq!(
        steps(&mut s, &[Mode::Continue, Mode::Continue]),
        ["in lib.mylib.tri: (* 3 n)", "value 6"]
    );
}

#[test]
fn a_breakpoint_on_an_unreached_member_is_accepted() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) n))\n(def h (fn (n) (+ n 1)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "h")]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 1"]);
}

#[test]
fn frames_show_locations_and_locals_by_source_name() {
    // Non-tail calls throughout, so every frame is still there.
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))",
        "(+ 0 (f 5))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let ts = s.frames().unwrap();
    assert_eq!(ts.len(), 1);
    assert!(ts[0].current);
    assert_eq!((ts[0].task, ts[0].elided), (0, 0));
    let fs: Vec<(String, Vec<(String, String)>)> = ts[0]
        .frames
        .iter()
        .map(|f| (f.location.render(), f.locals.clone()))
        .collect();
    assert_eq!(
        fs,
        [
            ("in g: (* n 2)".into(), vec![("n".into(), "6".into())]),
            (
                "in f: (g y)".into(),
                vec![("x".into(), "5".into()), ("y".into(), "6".into())]
            ),
            ("in expr: (f 5)".into(), vec![]),
        ]
    );
}

#[test]
fn large_values_are_cut() {
    let (cb, mut s, _, _) = session_cb(
        "(data L (N) (C Int L))\n(def up (fn (n acc) (if (< n 1) acc (up (- n 1) (C n acc)))))\n(def g (fn (l) l))",
        "(g (up 500 (N)))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let v = &s.frames().unwrap()[0].frames[0].locals[0].1;
    assert!(v.chars().count() <= 201 && v.ends_with('…'), "{v}");
}

#[test]
fn a_moved_pointer_local_is_not_read() {
    // `s` is consumed by the call to g (its last use), so f's frame no longer owns it.
    let (cb, mut sess, _, _) = session_cb(
        "(def g (fn (t) (string-length t)))\n(def f (fn (s) (+ 0 (g s))))",
        "(+ 0 (f \"abc\"))",
    );
    sess.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    sess.step(Mode::Continue).unwrap();
    let ts = sess.frames().unwrap();
    assert_eq!(
        ts[0].frames[0].locals,
        [("t".to_string(), "\"abc\"".to_string())]
    );
    assert_eq!(
        ts[0].frames[1].locals,
        [("s".to_string(), "<moved>".to_string())]
    );
}

#[test]
fn frames_at_a_fault_are_intact() {
    let (_, mut s, _, _) = session_cb("(def d (fn (x) (/ 10 x)))", "(+ 0 (d 0))");
    let r = s.step(Mode::Continue).unwrap();
    assert!(matches!(r.stop, Stop::Fault { last: true, .. }), "{r:?}");
    let ts = s.frames().unwrap();
    let fs: Vec<String> = ts[0].frames.iter().map(|f| f.location.render()).collect();
    assert_eq!(fs, ["in d: (/ 10 x)", "in expr: (d 0)"]);
    assert_eq!(ts[0].frames[0].locals, [("x".to_string(), "0".to_string())]);
}

#[test]
fn frames_list_every_live_task() {
    // The child sleeps first, so the entry task is parked in `await` when the child reaches f.
    let (cb, mut s, _, _) = session_cb(
        F,
        "(scope (fn (sc) (let ((t (spawn (fn () (let ((z (sleep 10))) (f 1))) sc))) \
         (let ((u (string-append \"a\" \"b\"))) (let ((n (await t))) (+ n (string-length u)))))))",
    );
    s.set_breaks(vec![brk(&cb, 1, "f")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(
        at(&r),
        "in f: (if (< x 2) x (+ (f (- x 1)) 1)) (task 1, spawned in `expr`)"
    );
    let ts = s.frames().unwrap();
    let tasks: Vec<(u32, Option<&str>, bool)> = ts
        .iter()
        .map(|t| (t.task, t.spawned_in.as_deref(), t.current))
        .collect();
    assert_eq!(tasks, [(0, None, false), (1, Some("expr"), true)]);
    // The entry task's top frame waits at the await (its pc rewound), between statements:
    // the string it still owns is shown.
    let top = &ts[0].frames[0];
    assert_eq!(top.location.render(), "in expr: (await t)");
    assert!(
        top.locals
            .contains(&("u".to_string(), "\"ab\"".to_string())),
        "{:?}",
        top.locals
    );
    assert!(!ts[1].frames.is_empty());
}

#[test]
fn closures_show_captured_locals_only() {
    // The lambda captures x but not y.
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n\
         (def f (fn (x y) (let ((h (fn (z) (+ 0 (g (+ x z)))))) (+ y (h 1)))))",
        "(+ 0 (f 5 7))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let ts = s.frames().unwrap();
    let lam = &ts[0].frames[1];
    assert_eq!(lam.location.render(), "in f: (g (+ x z))");
    assert_eq!(
        lam.locals,
        [
            ("x".to_string(), "5".to_string()),
            ("z".to_string(), "1".to_string())
        ]
    );
}

#[test]
fn a_frame_keeps_its_innermost_32_locals() {
    // x and a1 … a33: 34 binders in scope at the call.
    let lets: String = (1..=33)
        .map(|i| format!("(a{i} (+ x {i}))"))
        .collect::<Vec<_>>()
        .join(" ");
    let defs = format!("(def g (fn (n) n))\n(def f (fn (x) (let ({lets}) (+ 0 (g a33)))))");
    let (cb, mut s, _, _) = session_cb(&defs, "(+ 0 (f 0))");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let names: Vec<String> = s.frames().unwrap()[0].frames[1]
        .locals
        .iter()
        .map(|(n, _)| n.clone())
        .collect();
    let want: Vec<String> = (2..=33).map(|i| format!("a{i}")).collect();
    assert_eq!(names, want);
}

#[test]
fn frames_at_a_returned_stop_are_at_the_call() {
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (g x))) (+ y 1))))",
        "(f 5)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Finish]), ["returned 10 in f: (g x)"]);
    let top = &s.frames().unwrap()[0].frames[0];
    assert_eq!(top.location.render(), "in f: (g x)");
    // y is not bound yet.
    assert_eq!(top.locals, [("x".to_string(), "5".to_string())]);
}

#[test]
fn an_ended_session_has_no_frames_or_breakpoints() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    let g = brk(&cb, 1, "g");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
    assert_eq!(s.frames().unwrap_err(), DebugError::Ended);
    assert_eq!(s.set_breaks(vec![g]).unwrap_err(), DebugError::Ended);
}

#[test]
fn deep_stacks_are_elided_in_the_middle() {
    let (cb, mut s, _, _) = session_cb(
        "(def bottom (fn (z) z))\n(def down (fn (n) (if (< n 1) (+ 0 (bottom 0)) (+ 0 (down (- n 1))))))",
        "(+ 0 (down 100))",
    );
    s.set_breaks(vec![brk(&cb, 1, "bottom")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let t = &s.frames().unwrap()[0];
    // bottom, 101 frames of down, the entry.
    assert_eq!((t.frames.len(), t.elided), (64, 103 - 64));
    assert_eq!(t.frames[0].location.render(), "in bottom: z");
    assert_eq!(t.frames[63].location.render(), "in expr: (down 100)");
    let idx: Vec<usize> = [0, 47, 48, 63].iter().map(|&i| t.frames[i].index).collect();
    assert_eq!(idx, [0, 47, 48 + 39, 102]);
}

const ASKER: &str = "(effect Ask (ask : (-> Int)))\n(def two (fn () (+ (ask) (ask))))";

#[test]
fn next_over_a_perform_stops_in_the_clause() {
    let (mut s, _) = session(ASKER, "(handle (two) (ask (k) (k 5)))");
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Step, Next]);
    // into two, then (ask): next over it pauses in the clause, a return to the handle.
    assert!(r[3].contains("(k 5)"), "{r:?}");
}

#[test]
fn finish_follows_its_frame_across_a_suspension() {
    let (mut s, _) = session(ASKER, "(+ 0 (handle (two) (ask (k) (k 5))))");
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Step, Finish]);
    assert!(r.last().unwrap().starts_with("returned 10 in "), "{r:?}");
}

#[test]
fn a_finish_whose_frame_is_dropped_ends_at_the_next_stop() {
    // The second handle is the drop point after the clause, and its body the next stop.
    let (mut s, _) = session(
        ASKER,
        "(+ (handle (two) (ask (k) 5)) (handle 1 (ask (k) (k 1))))",
    );
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Step, Finish]);
    // two's frame was in the dropped segment: Returned without a value (Attached { dropping }).
    assert!(r.last().unwrap().starts_with("returned - in "), "{r:?}");
}

#[test]
fn frames_and_backtraces_inside_a_clause() {
    let (cb, mut s, _, _) = session_cb(ASKER, "(+ 0 (handle (two) (ask (k) (+ (k 5) (/ 1 0)))))");
    use Mode::*;
    // Step to the first (ask), then next into the clause: the frames are the clause's and the
    // entry's, not two's.
    let r = steps(&mut s, &[Step, Step, Step, Step, Next]);
    assert!(r[3].ends_with("(ask)") && r[4].contains("(k 5)"), "{r:?}");
    let fs = s.frames().unwrap();
    let names: Vec<&str> = fs[0]
        .frames
        .iter()
        .map(|f| f.location.name.as_str())
        .collect();
    assert_eq!(names, ["expr", "expr"], "{fs:?}");
    // A local holding a continuation shows as a function.
    assert!(
        fs[0].frames[0]
            .locals
            .contains(&("k".to_string(), "<function>".to_string())),
        "{fs:?}"
    );
    let r = s.step(Continue).unwrap();
    let Stop::Fault { backtrace, .. } = &r.stop else {
        panic!("{r:?}")
    };
    assert!(
        backtrace[0].contains("(/ 1 0)") && backtrace.iter().any(|l| l.contains("(handle")),
        "{backtrace:?}"
    );
    let _ = cb;
}

#[test]
fn debug_eval_refuses_a_user_effect() {
    let (cb, mut s, _, entry) = session_cb(ASKER, "(handle (two) (ask (k) (k 5)))");
    let e = eval_at(&cb, &entry, &mut s, 0, "(ask)").unwrap_err();
    assert!(format!("{e:?}").contains("debug.eval_effect"), "{e:?}");
}

/// `debug_eval` of `expr` in frame `frame` of the paused task, as `tests/debug_eval.rs` does it.
fn eval_at(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    frame: usize,
    expr: &str,
) -> Result<String, DebugError> {
    let site = s.frame_site(None, frame)?;
    let cx = cb.eval_context().unwrap();
    let at = match site.member {
        Some((h, i)) => alang_store::ProbeAt::Member(h, i),
        None => alang_store::ProbeAt::Entry(&entry.0, &entry.1),
    };
    let probe = cb
        .debug_probe(&cx, at, site.node, expr)
        .map_err(DebugError::Diagnostics)?;
    let cfg = Config::default();
    let ext = prepare_extension(
        cb,
        &cx,
        s.program(),
        &probe.def,
        &cfg,
        &mut Budget::new(&cfg),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .map_err(DebugError::Diagnostics)?;
    s.eval(site, ext, probe.scope, Halt::new())
}

#[test]
fn debug_eval_faults_on_a_perform_its_row_could_not_show() {
    // `g`'s row is ap's row variable, so the probe passes; the perform has no handler in the
    // sub-run (the backstop of Q6).
    let (cb, mut s, _, entry) = session_cb(
        &format!("{ASKER}\n(def ap (fn (g) (+ 0 (g 1))))"),
        "(handle (ap (fn (x) (+ x (ask)))) (ask (k) (k 5)))",
    );
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let e = eval_at(&cb, &entry, &mut s, 0, "(g 2)");
    assert!(
        matches!(&e, Err(DebugError::Effect(m)) if m.contains("Ask")),
        "{e:?}"
    );
    // A handle inside the expression runs.
    assert_eq!(
        eval_at(
            &cb,
            &entry,
            &mut s,
            0,
            "(handle (+ 1 (ask)) (ask (k) (k 10)))"
        )
        .unwrap(),
        "11"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 6"]);
}

const LR: &str = "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
                  (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))";

#[test]
fn step_enters_letrec_functions() {
    let (mut s, _) = session(LR, "(ev? 1)");
    use Mode::Step;
    assert_eq!(
        steps(&mut s, &[Step; 9]),
        [
            "in ev?: (letrec …)", // ev?'s body mark (also the letrec)
            "in ev?: (ev n)",
            "in ev?: (if (eq k 0) true (od (- k 1)))", // ev's body
            "in ev?: (eq k 0)",
            "in ev?: (od (- k 1))",
            "in ev?: (- k 1)",
            "in ev?: (if (eq k 0) false (ev (- k 1)))", // od's body
            "in ev?: (eq k 0)",
            "value false",
        ]
    );
}

#[test]
fn letrec_member_frames_show_their_locals_and_captures() {
    // od captures the outer n. The members are locals wherever they are in scope (LR1 FU-1):
    // in a member's frame (its siblings and itself) and in the letrec's body.
    let (mut s, _) = session(
        "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
         (od (fn (k) (if (eq k 0) (< n 0) (ev (- k 1)))))) (+ 0 (if (ev n) 1 0)))))",
        "(ev? 1)",
    );
    use Mode::Step;
    let r = steps(&mut s, &[Step; 9]);
    assert_eq!(r[8], "in ev?: (if (eq k 0) (< n 0) (ev (- k 1)))", "{r:?}");
    let ts = s.frames().unwrap();
    let fs: Vec<(String, Vec<(String, String)>)> = ts[0]
        .frames
        .iter()
        .map(|f| (f.location.render(), f.locals.clone()))
        .collect();
    let local = |n: &str, v: &str| (n.to_string(), v.to_string());
    assert_eq!(
        fs,
        [
            (
                "in ev?: (if (eq k 0) (< n 0) (ev (- k 1)))".into(),
                vec![
                    local("n", "1"),
                    local("ev", "<function>"),
                    local("od", "<function>"),
                    local("k", "0")
                ]
            ),
            (
                "in ev?: (ev n)".into(),
                vec![
                    local("n", "1"),
                    local("ev", "<moved>"),
                    local("od", "<moved>")
                ]
            ),
        ]
    );
    assert_eq!(
        ts[0].frames[0].location.path.as_deref(),
        Some("ev?/body/fn-body/bind[1]/fn-body")
    );
    // Paused in the letrec's body, before its call: the frame holds the group.
    let (mut s, _) = session(LR, "(ev? 1)");
    let r = steps(&mut s, &[Step; 2]);
    assert_eq!(r[1], "in ev?: (ev n)", "{r:?}");
    let ts = s.frames().unwrap();
    assert_eq!(
        ts[0].frames[0].locals,
        [
            local("n", "1"),
            local("ev", "<function>"),
            local("od", "<function>")
        ]
    );
}

#[test]
fn a_fault_inside_a_letrec_member_locates_to_its_source() {
    let (mut s, _) = session(
        "(def f (fn (n) (letrec ((g (fn (k) (if (eq k 0) (/ 1 k) (g (- k 1)))))) (+ 0 (g n)))))",
        "(+ 0 (f 2))",
    );
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault {
        code,
        location,
        backtrace,
        ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(code, "eval.div_by_zero");
    let location = location.as_ref().unwrap();
    assert_eq!(location.render(), "in f: (/ 1 k)");
    assert_eq!(
        location.path.as_deref(),
        Some("f/body/fn-body/bind[0]/fn-body/then")
    );
    assert_eq!(
        backtrace,
        &["in f: (/ 1 k)", "in f: (g n)", "in expr: (f 2)"]
    );
}

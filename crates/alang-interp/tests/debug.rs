//! Paused debug sessions: start, step, next, finish and continue, breakpoints and frames
//! (debugger spec §3).
use std::sync::Arc;
use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::Codebase;

/// A session over `expr` in a codebase with `defs`.
fn session(defs: &str, expr: &str) -> (Session, Report) {
    session_with(defs, expr, long(), IDLE)
}

/// `session` with its own run limits and idle timeout.
fn session_with(defs: &str, expr: &str, config: Config, idle: Duration) -> (Session, Report) {
    let (_, s, r) = session_in(codebase(defs), expr, config, idle);
    (s, r)
}

/// `session`, also returning the codebase.
fn session_cb(defs: &str, expr: &str) -> (Codebase, Session, Report) {
    session_in(codebase(defs), expr, long(), IDLE)
}

/// The default run limits with a timeout no test reaches.
fn long() -> Config {
    Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    }
}

fn codebase(defs: &str) -> Codebase {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(defs).unwrap();
    cb
}

/// A session over `expr` in `cb`.
fn session_in(
    cb: Codebase,
    expr: &str,
    config: Config,
    idle: Duration,
) -> (Codebase, Session, Report) {
    let cx = cb.eval_context().unwrap();
    let (d, e) = alang_syntax::parse_eval(expr).unwrap();
    let e = cx.resolve_expr(&d, &e).unwrap();
    let def = cx
        .convert(&alang_types::check_expr(cx.env(), &e).unwrap())
        .unwrap();
    let prog = prepare(
        &cb,
        &cx,
        &def,
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    let maps = Maps::build(&cb, &prog, Some((expr, &def)));
    drop(cx);
    let (s, r) = Session::start(Start {
        prog: Arc::new(prog),
        maps: Arc::new(maps),
        config,
        args: None,
        hold: false,
        idle,
    });
    (cb, s, r)
}

fn at(r: &Report) -> String {
    match &r.stop {
        Stop::Paused(l) => l.render(),
        Stop::Returned { value, location } => format!(
            "returned {} {}",
            value.as_deref().unwrap_or("-"),
            location.render()
        ),
        Stop::Value(v) => format!("value {v}"),
        Stop::Exited(n) => format!("exit {n}"),
        Stop::Fault { code, location, .. } => format!(
            "fault {code} {}",
            location.as_ref().map(|l| l.render()).unwrap_or_default()
        ),
    }
}

fn steps(s: &mut Session, modes: &[Mode]) -> Vec<String> {
    modes.iter().map(|m| at(&s.step(*m).unwrap())).collect()
}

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
    assert!(s.is_ended());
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
fn an_ended_session_stops_its_thread() {
    let (mut s, _) = session(F, "(f 5)");
    s.end();
    assert!(s.is_ended());
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn a_child_fault_that_ends_the_run_through_its_scope_is_reported_last() {
    let (mut s, _) = session(
        F,
        "(scope (fn (s) (let ((t (spawn s (fn () (/ 1 0))))) (let ((u (sleep 50))) 5))))",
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
    let (mut s, _) = session(F, "(scope (fn (s) (await (spawn s (fn () (/ 1 0))))))");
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
    let (mut s, _) = session_with(F, "(f 2)", config, Duration::from_millis(100));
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
    let (mut s, first) = session_with(
        "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))",
        "(count 20000 0)",
        config,
        IDLE,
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
        "(scope (fn (s) (let ((t (spawn s (fn () (f 1))))) (let ((v (await t))) (+ v 1)))))",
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

fn member(cb: &Codebase, name: &str) -> (alang_store::Hash, u32) {
    cb.eval_context().unwrap().resolver().term(name).unwrap()
}

#[test]
fn a_breakpoint_stops_on_every_entry() {
    let (cb, mut s, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (+ (g x) (g 1))))",
        "(f 5)",
    );
    assert!(s.set_break(member(&cb, "g"), true).unwrap());
    use Mode::Continue;
    assert_eq!(
        steps(&mut s, &[Continue, Continue, Continue]),
        ["in g: (* n 2)", "in g: (* n 2)", "value 12"]
    );
}

#[test]
fn a_disabled_breakpoint_no_longer_stops() {
    let (cb, mut s, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (+ (g x) (g 1))))",
        "(f 5)",
    );
    let g = member(&cb, "g");
    assert!(s.set_break(g, true).unwrap());
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in g: (* n 2)"]);
    assert!(s.set_break(g, false).unwrap());
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 12"]);
}

#[test]
fn a_breakpoint_stops_on_tail_recursive_entries() {
    let (cb, mut s, _) = session_cb(
        "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))",
        "(count 2 0)",
    );
    assert!(s.set_break(member(&cb, "count"), true).unwrap());
    let body = "in count: (if (< n 1) acc …)";
    use Mode::Continue;
    assert_eq!(
        steps(&mut s, &[Continue, Continue, Continue, Continue]),
        [body, body, body, "value 2"]
    );
}

#[test]
fn a_breakpoint_on_a_constant_stops_in_its_initializer() {
    let (cb, mut s, _) = session_cb("(def k (+ 1 2))\n(def f (fn (x) (+ x k)))", "(f 1)");
    assert!(s.set_break(member(&cb, "k"), true).unwrap());
    assert_eq!(
        steps(&mut s, &[Mode::Continue, Mode::Continue]),
        ["in k: (+ 1 2)", "value 4"]
    );
}

#[test]
fn breakpoints_on_namespaced_and_library_members() {
    let (cb, mut s, _) = session_cb(
        "(namespace geo)\n(def area (fn (w h) (* w h)))",
        "(geo.area 2 3)",
    );
    assert!(s.set_break(member(&cb, "geo.area"), true).unwrap());
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in geo.area: (* w h)"]);

    // A library member: pack a one-definition library, install it, and break on it.
    let lib = codebase("(namespace mylib)\n(def tri (fn (n) (* 3 n)))");
    let bundle = lib.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&bundle, None, "test").unwrap();
    let (cb, mut s, _) = session_in(cb, "(+ 0 (tri 2))", long(), IDLE);
    assert!(s.set_break(member(&cb, "lib.mylib.tri"), true).unwrap());
    assert_eq!(
        steps(&mut s, &[Mode::Continue, Mode::Continue]),
        ["in lib.mylib.tri: (* 3 n)", "value 6"]
    );
}

#[test]
fn a_breakpoint_on_an_unreached_member_is_accepted() {
    let (cb, mut s, _) = session_cb("(def g (fn (n) n))\n(def h (fn (n) (+ n 1)))", "(g 1)");
    assert!(!s.set_break(member(&cb, "h"), true).unwrap());
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 1"]);
}

#[test]
fn frames_show_locations_and_locals_by_source_name() {
    // Non-tail calls throughout, so every frame is still there.
    let (cb, mut s, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))",
        "(+ 0 (f 5))",
    );
    s.set_break(member(&cb, "g"), true).unwrap();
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
    let (cb, mut s, _) = session_cb(
        "(data L (N) (C Int L))\n(def up (fn (n acc) (if (< n 1) acc (up (- n 1) (C n acc)))))\n(def g (fn (l) l))",
        "(g (up 500 (N)))",
    );
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let v = &s.frames().unwrap()[0].frames[0].locals[0].1;
    assert!(v.chars().count() <= 201 && v.ends_with('…'), "{v}");
}

#[test]
fn a_moved_pointer_local_is_not_read() {
    // `s` is consumed by the call to g (its last use), so f's frame no longer owns it.
    let (cb, mut sess, _) = session_cb(
        "(def g (fn (t) (string-length t)))\n(def f (fn (s) (+ 0 (g s))))",
        "(+ 0 (f \"abc\"))",
    );
    sess.set_break(member(&cb, "g"), true).unwrap();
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
    let (_, mut s, _) = session_cb("(def d (fn (x) (/ 10 x)))", "(+ 0 (d 0))");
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
    let (cb, mut s, _) = session_cb(
        F,
        "(scope (fn (sc) (let ((t (spawn sc (fn () (let ((z (sleep 10))) (f 1)))))) \
         (let ((u (string-append \"a\" \"b\"))) (let ((n (await t))) (+ n (string-length u)))))))",
    );
    s.set_break(member(&cb, "f"), true).unwrap();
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
    let (cb, mut s, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n\
         (def f (fn (x y) (let ((h (fn (z) (+ 0 (g (+ x z)))))) (+ y (h 1)))))",
        "(+ 0 (f 5 7))",
    );
    s.set_break(member(&cb, "g"), true).unwrap();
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
    let (cb, mut s, _) = session_cb(&defs, "(+ 0 (f 0))");
    s.set_break(member(&cb, "g"), true).unwrap();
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
    let (cb, mut s, _) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (g x))) (+ y 1))))",
        "(f 5)",
    );
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Finish]), ["returned 10 in f: (g x)"]);
    let top = &s.frames().unwrap()[0].frames[0];
    assert_eq!(top.location.render(), "in f: (g x)");
    // y is not bound yet.
    assert_eq!(top.locals, [("x".to_string(), "5".to_string())]);
}

#[test]
fn an_ended_session_has_no_frames_or_breakpoints() {
    let (cb, mut s, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    let g = member(&cb, "g");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
    assert_eq!(s.frames().unwrap_err(), DebugError::Ended);
    assert_eq!(s.set_break(g, true).unwrap_err(), DebugError::Ended);
}

#[test]
fn deep_stacks_are_elided_in_the_middle() {
    let (cb, mut s, _) = session_cb(
        "(def bottom (fn (z) z))\n(def down (fn (n) (if (< n 1) (+ 0 (bottom 0)) (+ 0 (down (- n 1))))))",
        "(+ 0 (down 100))",
    );
    s.set_break(member(&cb, "bottom"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let t = &s.frames().unwrap()[0];
    // bottom, 101 frames of down, the entry.
    assert_eq!((t.frames.len(), t.elided), (64, 103 - 64));
    assert_eq!(t.frames[0].location.render(), "in bottom: z");
    assert_eq!(t.frames[63].location.render(), "in expr: (down 100)");
    let idx: Vec<usize> = [0, 47, 48, 63].iter().map(|&i| t.frames[i].index).collect();
    assert_eq!(idx, [0, 47, 48 + 39, 102]);
}

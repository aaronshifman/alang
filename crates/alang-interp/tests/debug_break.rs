//! Breakpoints at any node path (debugger D2a, B1–B3).
mod common;

use alang_interp::debug::*;
use std::cell::RefCell;
use std::time::{Duration, Instant};

use alang_interp::{Config, Halt, Slots};
use alang_store::Codebase;
use alang_syntax::Diagnostic;
use common::*;

const F: &str = "(def g (fn (n) (* n 2)))\n(def f (fn (x) (if (< x 2) (g x) (+ (g x) 1))))";

/// The breakpoint a stop reports, by id.
fn hit(r: &Report) -> Option<u32> {
    r.breakpoint.as_ref().map(|h| h.id)
}

#[test]
fn a_breakpoint_deep_inside_a_body_stops_there() {
    let (cb, mut s, _, _) = session_cb(F, "(+ (f 1) (f 5))");
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/else/arg[0]/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(at(&r), "in f: x");
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    // Only the else branch's call: (f 1) takes the then branch and never stops.
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 13"]);
}

#[test]
fn breakpoints_survive_a_pause_and_resume() {
    let (cb, mut s, _, _) = session_cb(F, "(+ (f 3) (f 4))");
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/else")])
        .unwrap();
    use Mode::*;
    let r = steps(&mut s, &[Continue, Step, Next, Continue, Continue]);
    assert_eq!(r[0], "in f: (+ (g x) 1)");
    assert_eq!(r[1], "in f: (g x)");
    assert_eq!(r[2], "in expr: (f 4)");
    assert_eq!(r[3], "in f: (+ (g x) 1)");
    assert_eq!(r[4], "value 16");
}

#[test]
fn a_bare_name_is_the_entry_breakpoint_and_set_breaks_replaces() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 3, "g")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(at(&r), "in g: (* n 2)");
    assert_eq!(hit(&r), Some(3));
    s.set_breaks(vec![]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

#[test]
fn a_stop_the_mode_makes_anyway_is_not_labelled() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 1, "f")]).unwrap();
    // The body: step stops there anyway.
    let r = s.step(Mode::Step).unwrap();
    assert_eq!(at(&r), "in f: (if (< x 2) (g x) (+ (g x) 1))");
    assert_eq!(r.breakpoint, None);
    // A stop only the breakpoint makes is labelled; the next stop is not.
    s.set_breaks(vec![brk(&cb, 2, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(2)));
    let r = s.step(Mode::Step).unwrap();
    assert_eq!(r.breakpoint, None, "{r:?}");
}

#[test]
fn a_breakpoint_stops_in_a_spawned_task_and_in_next() {
    let defs = "(def g (fn (n) (* n 2)))\n\
                (def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (g 1)) s))) (await a))))))";
    let (cb, mut s, _, _) = session_cb(defs, "(go unit)");
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Paused(l) = &r.stop else {
        panic!("{r:?}")
    };
    assert_ne!(l.task, 0, "{l:?}");
    assert_eq!(l.text.as_deref(), Some("(* n 2)"));
    assert_eq!(hit(&r), Some(1));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);

    // `next` over a call stops inside it at a breakpoint.
    let (cb, mut s, first, _) = session_cb(F, "(f 5)");
    assert_eq!(at(&first), "in expr: (f 5)");
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Next).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(1)));
}

#[test]
fn a_let_of_two_bindings_stops_once() {
    let (cb, mut s, _, _) = session_cb(
        "(def h (fn (x) (+ 1 (let ((a (+ x 1)) (b 2)) (+ a b)))))",
        "(h 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "h/body/fn-body/arg[1]")])
        .unwrap();
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in h: (let ((a (+ x 1)) (b 2)) (+ a b))", "value 5"]);
}

#[test]
fn a_multi_parameter_lambda_stops_where_its_closure_is_built() {
    let defs = "(def m (fn (x) (let ((k (fn (a b) (+ a b)))) (+ (k x 1) (k x 2)))))";
    let (cb, mut s, _, _) = session_cb(defs, "(m 1)");
    s.set_breaks(vec![brk(&cb, 1, "m/body/fn-body/bind[0]")])
        .unwrap();
    // Not where the closure is called: its inner lambda begins inside the closure.
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in m: (fn (a b) (+ a b))", "value 5"]);
    // A node in the closure's body stops in the closure, on every call.
    let (cb, mut s, _, _) = session_cb(defs, "(m 1)");
    s.set_breaks(vec![brk(&cb, 1, "m/body/fn-body/bind[0]/fn-body")])
        .unwrap();
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in m: (+ a b)", "in m: (+ a b)", "value 5"]);
}

#[test]
fn breakpoints_stop_inside_letrec_members() {
    // ev 3 -> od 2 -> ev 1 -> od 0 = 1.
    let defs = "(def p (fn (n) (letrec ((ev (fn (m) (if (< m 1) 0 (od (- m 1))))) \
                (od (fn (m) (if (< m 1) 1 (ev (- m 1)))))) (ev n))))";
    // A member's lambda stops once, where the group's closure is built.
    let (cb, mut s, _, _) = session_cb(defs, "(p 3)");
    s.set_breaks(vec![brk(&cb, 1, "p/body/fn-body/bind[1]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(
        (at(&r).as_str(), hit(&r)),
        ("in p: (fn (m) (if (< m 1) 1 (ev (- m 1))))", Some(1))
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 1"]);
    // A node in a member's body stops on each call that reaches it; a sibling's call (its
    // head is called directly) is a path too.
    let (cb, mut s, _, _) = session_cb(defs, "(p 3)");
    s.set_breaks(vec![
        brk(&cb, 1, "p/body/fn-body/bind[1]/fn-body/else"),
        brk(&cb, 2, "p/body/fn-body/bind[0]/fn-body/else/head"),
    ])
    .unwrap();
    let mut seen = Vec::new();
    loop {
        let r = s.step(Mode::Continue).unwrap();
        if !matches!(r.stop, Stop::Paused(_)) {
            break;
        }
        seen.push((at(&r), hit(&r)));
    }
    let want = |t: &str, id| (t.to_string(), Some(id));
    assert_eq!(
        seen,
        [
            want("in p: od", 2),
            want("in p: (ev (- m 1))", 1),
            want("in p: od", 2)
        ]
    );
}

#[test]
fn a_constants_body_and_its_nodes_stop_in_its_initializer() {
    let defs = "(def c (+ 1 2))\n(def f (fn (x) (+ x c)))";
    let (cb, mut s, _, _) = session_cb(defs, "(f 1)");
    let t = cb
        .debug_break_at(&cb.eval_context().unwrap(), "c/body")
        .unwrap();
    assert_eq!(t.at, BreakAt::Nodes(vec![0]));
    s.set_breaks(vec![brk(&cb, 1, "c/body"), brk(&cb, 2, "c/body/arg[1]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in c: (+ 1 2)", Some(1)));
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in c: 2", Some(2)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 4"]);
}

#[test]
fn two_breakpoints_at_one_mark_make_one_stop() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 1, "g"), brk(&cb, 2, "g/body/fn-body")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

/// B2's safeguard: one breakpoint naming two nodes that begin at one pc stops there once, and a
/// stop the step's mode makes at the first passes the second. `debug_break_at` keeps only
/// outermost nodes, which rarely share a pc, so the spec names `g`'s body call and its `n` by
/// hand.
#[test]
fn one_breakpoint_with_two_marks_at_one_pc_stops_once() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    let g = member(&cb, "g");
    let map = cb.source_map(&g.0, g.1).unwrap();
    let (call, n) = (
        map.nodes_at("g/body/fn-body")[0],
        map.nodes_at("g/body/fn-body/arg[0]")[0],
    );
    let both = BreakSpec {
        at: BreakAt::Nodes(vec![call, n]),
        ..brk(&cb, 1, "g/body/fn-body")
    };
    s.set_breaks(vec![both.clone()]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);

    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 2, "f/body/fn-body/else/arg[0]"), both])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in f: (g x)", Some(2)));
    // `step` stops at the call anyway (unlabelled); the breakpoint's `n` there passes.
    let r = s.step(Mode::Step).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", None));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

#[test]
fn a_breakpoint_stops_inside_a_finish() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    assert_eq!(
        steps(&mut s, &[Mode::Step]),
        ["in f: (if (< x 2) (g x) (+ (g x) 1))"]
    );
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Finish).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(1)));
}

/// A breakpoint replaced by an equal one while paused at it still passes its other marks at
/// that pc (`set_breaks` keeps what was consulted where).
#[test]
fn set_breaks_while_paused_keeps_the_pc_s_consulted_breakpoints() {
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
    s.set_breaks(vec![both.clone()]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in g: (* n 2)"]);
    s.set_breaks(vec![both]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

/// Breakpoints set while paused apply to the marks still to come at the paused pc.
#[test]
fn breakpoints_set_while_paused_apply_at_the_same_pc() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    assert_eq!(
        steps(&mut s, &[Mode::Step]),
        ["in f: (if (< x 2) (g x) (+ (g x) 1))"]
    );
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/cond/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in f: x", Some(1)));
}

const COUNT: &str = "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))";

/// The first error code of a stop's breakpoint.
fn error_code(r: &Report) -> String {
    let h = r.breakpoint.as_ref().unwrap_or_else(|| panic!("{r:?}"));
    let e = h.error.as_ref().unwrap_or_else(|| panic!("{r:?}"));
    e[0].code.clone()
}

#[test]
fn a_conditional_breakpoint_stops_only_when_true() {
    let (cb, mut s, _, e) = session_cb(COUNT, "(count 5 0)");
    s.set_breaks(vec![brk_when(&cb, 1, "count", "(eq n 2)")])
        .unwrap();
    let mut t = typer(&cb);
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "2");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "acc").unwrap(), "3");
    assert_eq!(at(&s.step_with(Mode::Continue, &mut t).unwrap()), "value 5");
}

/// D1.5 typing: `x : a` holding an Int is an Int in the condition.
#[test]
fn a_condition_uses_a_local_refined_by_its_value() {
    let (cb, mut s, _, e) = session_cb(
        "(def id (fn (x) x))\n(def run (fn (k) (+ (id k) (id (+ k 10)))))",
        "(run 1)",
    );
    s.set_breaks(vec![brk_when(&cb, 1, "id", "(> x 5)")])
        .unwrap();
    let mut t = typer(&cb);
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    // The second call.
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "11");
    assert_eq!(
        at(&s.step_with(Mode::Continue, &mut t).unwrap()),
        "value 12"
    );
}

/// What each typing request gave: whether typed for every instance, or the first error code.
type Requests = RefCell<Vec<Result<bool, String>>>;

/// `typer`, noting each request's outcome in `requests`.
fn counting<'a>(
    cb: &'a Codebase,
    requests: &'a Requests,
) -> impl FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + 'a {
    let mut inner = typer(cb);
    move |r| {
        let c = inner(r);
        requests.borrow_mut().push(
            c.as_ref()
                .map(|c| c.every_instance)
                .map_err(|e| e[0].code.clone()),
        );
        c
    }
}

#[test]
fn compiled_conditions_are_cached_by_shape() {
    let requests = Requests::default();
    // count's n is an Int (no type variable): typed once, for every instance, for six hits;
    // replacing the breakpoint by an equal one keeps it.
    let (cb, mut s, _, _) = session_cb(COUNT, "(count 5 0)");
    let spec = brk_when(&cb, 1, "count", "(eq n 2)");
    s.set_breaks(vec![spec.clone()]).unwrap();
    let mut t = counting(&cb, &requests);
    s.step_with(Mode::Continue, &mut t).unwrap();
    s.set_breaks(vec![spec]).unwrap();
    assert_eq!(at(&s.step_with(Mode::Continue, &mut t).unwrap()), "value 5");
    assert_eq!(*requests.borrow(), [Ok(true)]);
    // id's x : a holding Ints: typed at that shape, once for its three hits; a String is
    // another shape, typed again (and `>` refuses it).
    requests.borrow_mut().clear();
    let (cb, mut s, _, e) = session_cb(
        "(def id (fn (x) x))\n\
         (def run (fn (k) (+ (id k) (+ (id (+ k 1)) (id 30)))))\n\
         (def run2 (fn (k) (let ((s (id \"a\"))) (run k))))",
        "(run2 1)",
    );
    s.set_breaks(vec![brk_when(&cb, 1, "id", "(> x 5)")])
        .unwrap();
    let mut t = counting(&cb, &requests);
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert!(error_code(&r).starts_with("type."), "{r:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "\"a\"");
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "30");
    let codes = requests.borrow().clone();
    assert_eq!(codes.len(), 2, "{codes:?}");
    assert!(
        codes[0].as_ref().is_err_and(|c| c.starts_with("type.")),
        "{codes:?}"
    );
    assert_eq!(codes[1], Ok(false));
}

#[test]
fn a_condition_that_fails_to_type_or_faults_stops_with_the_error() {
    let stop = |when: &str| {
        let (cb, mut s, _, _) = session_cb(COUNT, "(count 5 0)");
        s.set_breaks(vec![brk_when(&cb, 1, "count", when)]).unwrap();
        let r = s.step_with(Mode::Continue, &mut typer(&cb)).unwrap();
        assert!(at(&r).starts_with("in count: (if (< n 1) acc"), "{r:?}");
        (error_code(&r), s, cb)
    };
    let (code, mut s, cb) = stop("(+ n true)");
    assert!(code.starts_with("type."), "{code}");
    // Not kept: the next hit types it again, and stops again.
    let r = s.step_with(Mode::Continue, &mut typer(&cb)).unwrap();
    assert!(error_code(&r).starts_with("type."), "{r:?}");
    assert_eq!(stop("(eq (/ n 0) 1)").0, "eval.div_by_zero");
    // Typed, and refused: io (A16).
    let (code, ..) = stop("(let ((u (println \"x\"))) (eq n 1))");
    assert_eq!(code, "debug.eval_effect");
}

#[test]
fn a_condition_must_be_a_bool() {
    let (cb, mut s, _, _) = session_cb(COUNT, "(count 5 0)");
    s.set_breaks(vec![brk_when(&cb, 1, "count", "n")]).unwrap();
    let r = s.step_with(Mode::Continue, &mut typer(&cb)).unwrap();
    assert_eq!(error_code(&r), "debug.condition_type");
    // No user type prints as the built-in `Bool`: none can be named so.
    let mut cb = Codebase::open_in_memory().unwrap();
    assert!(cb.define("(data Bool (T) (F))").is_err());
    assert!(cb.define("(data geo.Bool (T) (F))").is_err());
}

#[test]
fn step_without_a_typer_reports_no_typer() {
    let (cb, mut s, _, _) = session_cb(COUNT, "(count 5 0)");
    s.set_breaks(vec![brk_when(&cb, 1, "count", "(eq n 2)")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(error_code(&r), "debug.no_typer");
}

/// While the front end types a condition the session holds no eval slot (B5).
#[test]
fn typing_a_condition_gives_the_slot_back() {
    let slots = Slots::new(1);
    let opts = Opts {
        slots: Some(slots.clone()),
        ..Opts::default()
    };
    let (cb, mut s, _, _) = session_opts(COUNT, "(count 5 0)", opts);
    s.set_breaks(vec![brk_when(&cb, 1, "count", "(eq n 2)")])
        .unwrap();
    let mut inner = typer(&cb);
    let mut running = Vec::new();
    let mut t = |r: &TypeRequest| {
        running.push(slots.running());
        inner(r)
    };
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    assert_eq!(running, [0]);
}

/// An interrupt requested while a condition is typed stops at that mark as an interrupt: no
/// breakpoint label, no error. The condition is kept and runs at the next hits.
#[test]
fn an_interrupt_while_a_condition_is_typed_is_no_breakpoint_error() {
    let interrupt = Halt::new();
    let opts = Opts {
        interrupt: interrupt.clone(),
        ..Opts::default()
    };
    let (cb, mut s, _, e) = session_opts(COUNT, "(count 5 0)", opts);
    s.set_breaks(vec![brk_when(&cb, 1, "count", "(eq n 2)")])
        .unwrap();
    let mut inner = typer(&cb);
    let mut t = |r: &TypeRequest| {
        interrupt.request();
        inner(r)
    };
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert!(r.interrupted, "{r:?}");
    assert_eq!(r.breakpoint, None, "{r:?}");
    assert!(at(&r).starts_with("in count: (if (< n 1) acc"), "{r:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "5");
    // The interrupt is taken: the next step runs to the condition's hit.
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert!(!r.interrupted, "{r:?}");
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "2");
}

/// An interrupt halts a condition that loops; the stop is the interrupt's, not an
/// `eval.cancelled` breakpoint error.
#[test]
fn an_interrupt_while_a_condition_runs_is_no_breakpoint_error() {
    let interrupt = Halt::new();
    let opts = Opts {
        interrupt: interrupt.clone(),
        ..with_config(Config {
            max_steps: u64::MAX,
            ..long()
        })
    };
    let (cb, mut s, _, _) = session_opts(
        "(def spin (fn (n) (if (< n 0) true (spin (+ n 1)))))\n(def g (fn (n) (* n 2)))",
        "(g 4)",
        opts,
    );
    s.set_breaks(vec![brk_when(&cb, 1, "g", "(spin n)")])
        .unwrap();
    let i = interrupt.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(200));
        i.request();
    });
    let t = Instant::now();
    let r = s.step_with(Mode::Continue, &mut typer(&cb)).unwrap();
    assert!(t.elapsed() < Duration::from_secs(60), "{:?}", t.elapsed());
    assert!(r.interrupted, "{r:?}");
    assert_eq!(r.breakpoint, None, "{r:?}");
    assert_eq!(at(&r), "in g: (* n 2)");
    assert!(!interrupt.is_requested());
    s.set_breaks(vec![]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 8"]);
}

/// A false condition over a heap value, hit at every call: the run's value is right and the
/// condition's runs leave the heap as they found it (the session checks for leaks).
#[test]
fn a_false_condition_over_a_string_leaves_the_heap_balanced() {
    let opts = with_config(Config {
        check_leaks: true,
        ..long()
    });
    let (cb, mut s, _, _) = session_opts(
        "(def grow (fn (n s) (if (< n 1) (string-length s) (grow (- n 1) (string-append s \"ab\")))))",
        "(grow 40 \"\")",
        opts,
    );
    s.set_breaks(vec![brk_when(
        &cb,
        1,
        "grow",
        "(eq (string-length (string-append s \"x\")) 8)",
    )])
    .unwrap();
    let requests = Requests::default();
    let r = s
        .step_with(Mode::Continue, &mut counting(&cb, &requests))
        .unwrap();
    assert_eq!(at(&r), "value 80", "{r:?}");
    assert_eq!(*requests.borrow(), [Ok(true)]);
}

/// Two conditional breakpoints at one mark: the first is false, the second true and labels
/// the stop. Each is typed once, and the first is not run again at that pc when the run
/// resumes from the stop.
#[test]
fn of_two_conditions_at_one_mark_the_true_one_labels_the_stop() {
    let (cb, mut s, _, e) = session_cb(COUNT, "(count 5 0)");
    s.set_breaks(vec![
        brk_when(&cb, 1, "count", "(eq n 99)"),
        brk_when(&cb, 2, "count", "(eq n 3)"),
    ])
    .unwrap();
    let requests = RefCell::new(Vec::new());
    let mut inner = typer(&cb);
    let mut t = |r: &TypeRequest| {
        requests.borrow_mut().push(r.id);
        inner(r)
    };
    let r = s.step_with(Mode::Continue, &mut t).unwrap();
    assert_eq!(r.breakpoint, Some(BreakHit { id: 2, error: None }));
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "3");
    assert_eq!(at(&s.step_with(Mode::Continue, &mut t).unwrap()), "value 5");
    assert_eq!(*requests.borrow(), [1, 2]);
}

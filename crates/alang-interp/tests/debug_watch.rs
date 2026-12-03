//! Watchpoints on Refs, Arrays and Array elements (debugger D2a, B6–B8).
mod common;

use alang_interp::Config;
use alang_interp::debug::*;
use common::*;

const BUMP: &str = "(def bump (fn (r n) (if (< n 1) (ref-get r) (let ((u (ref-set! (+ (ref-get r) 1) r))) (bump r (- n 1))))))\n\
                    (def run (fn (k) (let ((r (ref 0))) (bump r k))))";

/// Limits no test reaches, and the session's end checks that every object was released.
fn leak_checked() -> Opts {
    with_config(Config {
        check_leaks: true,
        ..long()
    })
}

/// The first diagnostic code of a refused watch.
fn refused(r: Result<WatchInfo, DebugError>) -> String {
    match r {
        Err(DebugError::Diagnostics(ds)) => ds[0].code.clone(),
        r => panic!("{r:?}"),
    }
}

#[test]
fn a_watch_on_a_ref_stops_after_each_change() {
    let (cb, mut s, _, e) = session_opts(BUMP, "(run 2)", leak_checked());
    s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    let w = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    assert_eq!((w.id, w.target.as_str(), w.index), (1, "r", None));
    assert_eq!(w.value, "(ref 0)");
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Watched {
        watch,
        target,
        index,
        old,
        new,
        compared,
        location,
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(
        (
            *watch,
            target.as_str(),
            *index,
            old.as_deref(),
            new.as_str()
        ),
        (1, "r", None, Some("0"), "1")
    );
    assert!(*compared);
    assert!(location.render().starts_with("in bump:"), "{location:?}");
    assert_eq!(r.breakpoint, None);
    // Paused in the writing frame, just after the write.
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ref-get r)").unwrap(), "1");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "2");
    assert_eq!(
        at(&s.step(Mode::Continue).unwrap()),
        "watch 1 1 -> 2 in bump: (ref-set! (+ (ref-get r) 1) r)"
    );
    assert_eq!(s.watches().unwrap()[0].value, "(ref 2)");
    // The watched Ref is released at the end: the leak check passes.
    assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 2");
}

#[test]
fn a_watch_stops_in_every_mode() {
    let (cb, mut s, _, e) = session_cb(BUMP, "(run 1)");
    s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    // `finish` from bump's first frame: the write happens before it returns.
    let r = s.step(Mode::Finish).unwrap();
    assert!(matches!(r.stop, Stop::Watched { .. }), "{r:?}");
    // A step from the watch stop stops at the next node.
    let r = s.step(Mode::Step).unwrap();
    assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
}

#[test]
fn a_write_of_an_equal_value_does_not_stop() {
    let (cb, mut s, _, e) = session_opts(
        "(def same (fn (r) (let ((u (ref-set! (ref-get r) r))) (let ((v (ref-set! 7 r))) (ref-get r)))))\n\
         (def run (fn (k) (let ((r (ref k))) (same r))))",
        "(run 7)",
        leak_checked(),
    );
    s.set_breaks(vec![brk(&cb, 1, "same")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 7"]);
}

#[test]
fn a_ref_of_functions_stops_on_every_write_and_says_so() {
    let (cb, mut s, _, e) = session_opts(
        "(def fns (fn (r) (let ((u (ref-set! (ref-get r) r))) ((ref-get r) 1))))\n\
         (def run (fn (k) (let ((r (ref (fn (x) (+ x k))))) (fns r))))",
        "(run 2)",
        leak_checked(),
    );
    s.set_breaks(vec![brk(&cb, 1, "fns")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Watched {
        compared, old, new, ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    // The same closure written back: no `eq` to tell, so it stops.
    assert!(!compared, "{r:?}");
    assert_eq!(old.as_deref(), Some(new.as_str()));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
}

const FILL: &str = "(def fill (fn (a) (let ((u (array-set! 0 5 a)) (v (array-set! 2 7 a)) (w (array-push! 9 a)) (x (array-set! 1 0 a))) (array-length a))))\n\
                    (def run (fn (k) (let ((a (array-new 3 k))) (fill a))))";

#[test]
fn an_array_element_watch_sees_only_its_index() {
    let (cb, mut s, _, e) = session_opts(FILL, "(run 0)", leak_checked());
    s.set_breaks(vec![brk(&cb, 1, "fill")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    let w = watch_at(&cb, &e, &mut s, 0, "a", Some(2)).unwrap();
    assert_eq!((w.index, w.value.as_str()), (Some(2), "0"));
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert!(r[0].starts_with("watch 1[2] 0 -> 7 in fill:"), "{r:?}");
    assert_eq!(r[1], "value 4");
}

#[test]
fn an_array_watch_sees_every_set_and_push() {
    let (cb, mut s, _, e) = session_opts(FILL, "(run 0)", leak_checked());
    s.set_breaks(vec![brk(&cb, 1, "fill")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    let w = watch_at(&cb, &e, &mut s, 0, "a", None).unwrap();
    assert_eq!(w.value, "(array 0 0 0)");
    // `(array-set! 1 0 a)` writes what is there: no stop.
    let r = steps(&mut s, &[Mode::Continue; 4]);
    let heads: Vec<&str> = r.iter().map(|l| l.split(" in ").next().unwrap()).collect();
    assert_eq!(
        heads,
        [
            "watch 1[0] 0 -> 5",
            "watch 1[2] 0 -> 7",
            "watch 1[3] - -> 9",
            "value 4"
        ]
    );
}

#[test]
fn a_watch_in_another_task_names_the_writing_frame() {
    let (cb, mut s, _, e) = session_opts(
        "(def tw2 (fn (r) (let ((v (ref-set! 5 r))) (ref-get r))))\n\
         (def tw (fn (u) (let ((r (ref 0))) (tw2 r))))\n\
         (def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (tw unit)) s))) (await a))))))",
        "(go unit)",
        leak_checked(),
    );
    s.set_breaks(vec![brk(&cb, 1, "tw2")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert!(at(&r).contains("(task 1, spawned in `go`)"), "{r:?}");
    s.set_breaks(vec![]).unwrap();
    watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Watched { location, .. } = &r.stop else {
        panic!("{r:?}")
    };
    assert_eq!(location.task, 1, "{r:?}");
    assert!(location.render().starts_with("in tw2:"), "{r:?}");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 5"]);
}

#[test]
fn unwatch_and_the_wrong_targets() {
    let (cb, mut s, _, e) = session_opts(
        &format!("{BUMP}\n(def arr (fn (a) (array-length a)))"),
        "(+ (run 2) (arr (array-new 2 0)))",
        leak_checked(),
    );
    s.set_breaks(vec![brk(&cb, 1, "bump")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![brk(&cb, 2, "arr")]).unwrap();
    assert_eq!(
        refused(watch_at(&cb, &e, &mut s, 0, "(ref 1)", None)),
        "debug.watch_fresh"
    );
    assert_eq!(
        refused(watch_at(&cb, &e, &mut s, 0, "n", None)),
        "debug.watch_type"
    );
    assert_eq!(
        refused(watch_at(&cb, &e, &mut s, 0, "r", Some(0))),
        "debug.watch_type"
    );
    let w = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    let w2 = watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
    assert_eq!((w.id, w2.id), (1, 2));
    assert_eq!(s.watches().unwrap().len(), 2);
    assert!(s.unwatch(1).unwrap());
    assert!(!s.unwatch(1).unwrap());
    assert!(s.unwatch(2).unwrap());
    assert_eq!(s.watches().unwrap(), []);
    // No stop in bump: the next is the breakpoint in arr.
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.breakpoint.as_ref().map(|h| h.id), Some(2), "{r:?}");
    assert_eq!(
        refused(watch_at(&cb, &e, &mut s, 0, "a", Some(2))),
        "debug.watch_index"
    );
    // A watch the program never writes again, left in place at the end.
    watch_at(&cb, &e, &mut s, 0, "a", Some(1)).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 4"]);
}

/// A write whose primitive faults (an index out of range) is released by the fault; the run
/// goes on (the fault is caught) with the heap balanced.
#[test]
fn a_faulting_write_to_a_watched_array_leaves_nothing_held() {
    let (cb, mut s, _, e) = session_opts(
        "(def bad (fn (a) (let ((r (catch-fault (fn () (array-set! 5 1 a))))) (let ((u (array-set! 0 2 a))) (array-get 0 a)))))\n\
         (def run (fn (k) (let ((a (array-new 2 k))) (bad a))))",
        "(run 0)",
        leak_checked(),
    );
    s.set_breaks(vec![brk(&cb, 1, "bad")]).unwrap();
    s.step(Mode::Continue).unwrap();
    s.set_breaks(vec![]).unwrap();
    watch_at(&cb, &e, &mut s, 0, "a", None).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: false, .. } if code == "eval.index_out_of_bounds"),
        "{r:?}"
    );
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert!(r[0].starts_with("watch 1[0] 0 -> 2 in bad:"), "{r:?}");
    assert_eq!(r[1], "value 2");
}

//! Debug sessions as pooled runs (C5 plan, A7): a session holds a pool slot only while it
//! runs, and an interrupt pauses a running step at its next stop.
mod common;

use std::time::{Duration, Instant};

use alang_interp::debug::*;
use alang_interp::*;
use common::*;

#[test]
fn a_paused_session_holds_no_slot_and_a_running_one_does() {
    let slots = Slots::new(1);
    let (_cb, mut s, _, _) = session_opts(
        "(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))",
        "(count 3)",
        Opts {
            slots: Some(slots.clone()),
            ..Opts::default()
        },
    );
    // Paused at the first stop: the slot is free.
    assert_eq!(slots.running(), 0);
    let held = slots.acquire(&Halt::new()).unwrap();
    // A step must wait for the slot.
    let t = std::thread::spawn(move || s.step(Mode::Continue).map(|r| r.stop));
    std::thread::sleep(Duration::from_millis(200));
    assert!(!t.is_finished());
    drop(held);
    assert_eq!(t.join().unwrap().unwrap(), Stop::Value("0".into()));
    assert_eq!(slots.running(), 0);
}

#[test]
fn a_debug_eval_takes_a_slot_for_its_sub_run() {
    let slots = Slots::new(1);
    let (cb, mut s, _, entry) = session_opts(
        "(def g (fn (n) n))",
        "(g 1)",
        Opts {
            slots: Some(slots.clone()),
            ..Opts::default()
        },
    );
    let held = slots.acquire(&Halt::new()).unwrap();
    let (site, ext, scope) = probe(&cb, &mut s, &entry, "(+ 1 2)");
    let t = std::thread::spawn(move || {
        let v = s.eval(site, ext, scope, Halt::new());
        (v, s)
    });
    std::thread::sleep(Duration::from_millis(200));
    assert!(!t.is_finished());
    drop(held);
    let (v, _s) = t.join().unwrap();
    assert_eq!(v.unwrap(), "3");
    // Paused again: the slot is free.
    assert_eq!(slots.running(), 0);
}

#[test]
fn a_halted_debug_eval_is_cancelled_and_the_session_stays_paused() {
    let (cb, mut s, _, entry) = session_opts(
        "(def spin (fn (n) (spin (+ n 1))))\n(def g (fn (n) n))",
        "(g 1)",
        with_config(Config {
            max_steps: u64::MAX,
            ..long()
        }),
    );
    let (site, ext, scope) = probe(&cb, &mut s, &entry, "(spin 0)");
    let halt = Halt::new();
    let h = halt.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(200));
        h.request();
    });
    match s.eval(site, ext, scope, halt) {
        Err(DebugError::Diagnostics(ds)) => assert_eq!(ds[0].code, "eval.cancelled", "{ds:?}"),
        other => panic!("{other:?}"),
    }
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("1".into())
    );
}

fn spinning(interrupt: Halt) -> Session {
    let (_cb, s, _, _) = session_opts(
        "(def spin (fn (n) (spin (+ n 1))))",
        "(spin 0)",
        Opts {
            interrupt,
            ..with_config(Config {
                max_steps: u64::MAX,
                ..long()
            })
        },
    );
    s
}

fn interrupt_after(interrupt: &Halt, d: Duration) {
    let i = interrupt.clone();
    std::thread::spawn(move || {
        std::thread::sleep(d);
        i.request();
    });
}

#[test]
fn an_interrupt_pauses_a_running_step_at_the_next_stop() {
    for mode in [Mode::Continue, Mode::Finish] {
        let interrupt = Halt::new();
        let mut s = spinning(interrupt.clone());
        interrupt_after(&interrupt, Duration::from_millis(200));
        let t = Instant::now();
        let r = s.step(mode).unwrap();
        assert!(r.interrupted, "{mode:?}: {r:?}");
        assert!(
            matches!(&r.stop, Stop::Paused(l) if l.render().starts_with("in spin")),
            "{mode:?}: {r:?}"
        );
        assert!(t.elapsed() < Duration::from_secs(60), "{:?}", t.elapsed());
        // The interrupt is taken: the session is still usable, and the next step is ordinary.
        let r = s.step(Mode::Step).unwrap();
        assert!(!r.interrupted, "{r:?}");
        assert!(matches!(r.stop, Stop::Paused(_)), "{r:?}");
    }
}

#[test]
fn an_ordinary_step_is_not_interrupted() {
    let (mut s, r) = session("(def g (fn (n) n))", "(g 1)");
    assert!(!r.interrupted);
    assert!(!s.step(Mode::Step).unwrap().interrupted);
}

/// The site, extension and scope for evaluating `expr` in the paused frame 0.
fn probe(
    cb: &alang_store::Codebase,
    s: &mut Session,
    entry: &Entry,
    expr: &str,
) -> (
    FrameSite,
    alang_lower::Program,
    Vec<(alang_store::Binder, String, bool)>,
) {
    let site = s.frame_site(None, 0).unwrap();
    let at = match site.member {
        Some((h, i)) => alang_store::ProbeAt::Member(h, i),
        None => alang_store::ProbeAt::Entry(&entry.0, &entry.1),
    };
    let cx = cb.eval_context().unwrap();
    let probe = cb.debug_probe(&cx, at, site.node, expr).unwrap();
    let config = long();
    let ext = prepare_extension(
        cb,
        &cx,
        s.program(),
        &probe.def,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::with_limit(0),
        &mut Expansions::default(),
    )
    .unwrap();
    (site, ext, probe.scope)
}

#[test]
fn a_halted_debug_eval_does_not_wait_for_a_slot() {
    let slots = Slots::new(1);
    let (cb, mut s, _, entry) = session_opts(
        "(def g (fn (n) n))",
        "(g 1)",
        Opts {
            slots: Some(slots.clone()),
            ..Opts::default()
        },
    );
    let _held = slots.acquire(&Halt::new()).unwrap();
    let (site, ext, scope) = probe(&cb, &mut s, &entry, "(+ 1 2)");
    let halt = Halt::new();
    halt.request();
    match s.eval(site, ext, scope, halt) {
        Err(DebugError::Diagnostics(ds)) => assert_eq!(ds[0].code, "eval.cancelled", "{ds:?}"),
        other => panic!("{other:?}"),
    }
    // Still paused, and still holding no slot.
    assert_eq!(slots.running(), 1);
    assert!(s.frames().is_ok());
}

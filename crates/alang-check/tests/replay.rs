//! Replaying a failing check as a paused debug session (debugger spec §2, A19).

use std::sync::Arc;
use std::time::Duration;

use alang_check::{CheckConfig, Replay, Scope, Status, check};
use alang_interp::debug::{IDLE, Maps, Mode, Report, Session, Start, Stop};
use alang_store::Codebase;

/// Checks everything with deadlines no slow machine reaches.
fn check_all(cb: &mut Codebase) -> Vec<alang_check::CheckResult> {
    let d = CheckConfig::default();
    let cfg = CheckConfig {
        time: Duration::from_secs(60),
        trial: alang_interp::Config {
            timeout: Duration::from_secs(30),
            ..d.trial.clone()
        },
        ..d
    };
    check(cb, &Scope::All, &cfg).unwrap()
}

fn start(cb: &Codebase, r: &Replay) -> (Session, Report) {
    let maps = Maps::build(cb, &r.prog, None);
    Session::start(Start {
        hold: !r.args.is_empty(),
        args: Some(r.args_builder()),
        prog: Arc::new(r.prog.clone()),
        maps: Arc::new(maps),
        config: r.config.clone(),
        idle: IDLE,
    })
}

#[test]
fn a_failing_law_replays_paused_at_its_entry_with_the_recorded_arguments() {
    let mut cb = Codebase::open_in_memory().unwrap();
    // A law that fails for every n > 3; check shrinks it to n = 4.
    cb.define("(def small (fn (n) (< n 4)))\n(law all_small (fn (n) (if (< n 0) true (small n))))")
        .unwrap();
    let results = check_all(&mut cb);
    assert_eq!(results[0].status, Status::Failed, "{results:?}");
    let r = alang_check::replay(&cb, "all_small", None).unwrap();
    assert_eq!(r.args.iter().map(|v| v.source()).collect::<Vec<_>>(), ["4"]);
    assert_eq!(r.implementation, None);
    assert_eq!(r.fault, None);
    let (mut s, first) = start(&cb, &r);
    let Stop::Paused(l) = &first.stop else {
        panic!("{first:?}")
    };
    assert_eq!(l.render(), "in all_small: (if (< n 0) true (small n))");
    assert_eq!(
        s.frames().unwrap()[0].frames[0].locals,
        [("n".to_string(), "4".to_string())]
    );
    // Continuing reproduces the failure: the property returns false.
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("false".into())
    );
}

#[test]
fn a_faulting_spec_property_replays_to_the_same_fault() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def recip (fn (n) (/ 100 n)))\n\
         (spec recip : (-> Int Int) (prop agrees (fn (n) (eq (recip n) (recip n)))))",
    )
    .unwrap();
    let results = check_all(&mut cb);
    assert_eq!(results[0].status, Status::Failed, "{results:?}");
    let r = alang_check::replay(&cb, "recip/agrees", None).unwrap();
    assert_eq!(r.args.iter().map(|v| v.source()).collect::<Vec<_>>(), ["0"]);
    // The implementation defaults to the spec's current definition.
    let recip = cb.eval_context().unwrap().resolver().term("recip").unwrap();
    let imp = r.implementation.unwrap();
    assert_eq!((imp.hash, imp.idx), recip);
    let recorded = r.fault.clone().unwrap();
    assert!(recorded.starts_with("eval.div_by_zero:"), "{recorded}");
    let (mut s, first) = start(&cb, &r);
    let Stop::Paused(l) = &first.stop else {
        panic!("{first:?}")
    };
    // Paused inside the property, its input bound.
    assert!(
        l.render().starts_with("in recip/agrees: "),
        "{}",
        l.render()
    );
    let frames = s.frames().unwrap();
    assert!(
        frames[0].frames[0]
            .locals
            .contains(&("n".to_string(), "0".to_string())),
        "{frames:?}"
    );
    // Continuing reaches the recorded fault, inside the implementation.
    let Stop::Fault { code, location, .. } = s.step(Mode::Continue).unwrap().stop else {
        panic!("expected a fault")
    };
    assert_eq!(code, "eval.div_by_zero");
    assert_eq!(location.unwrap().render(), "in recip: (/ 100 n)");
}

#[test]
fn an_explicit_implementation_is_used() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def recip (fn (n) (/ 100 n)))\n\
         (spec recip : (-> Int Int) (prop agrees (fn (n) (eq (recip n) (recip n)))))",
    )
    .unwrap();
    check_all(&mut cb);
    let r = alang_check::replay(&cb, "recip/agrees", Some("recip")).unwrap();
    assert!(r.implementation.is_some());
    // An implementation never checked against the property has no failure.
    cb.define("(def other (fn (n) n))").unwrap();
    let e = alang_check::replay(&cb, "recip/agrees", Some("other"))
        .err()
        .unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
    let e = alang_check::replay(&cb, "recip/agrees", Some("missing"))
        .err()
        .unwrap();
    assert_eq!(e[0].code, "store.not_found");
}

#[test]
fn no_failure_is_reported() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(law ok (fn (n) (eq n n)))").unwrap();
    // Not checked yet: no record at all.
    let e = alang_check::replay(&cb, "ok", None).err().unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
    // Checked and passing.
    check_all(&mut cb);
    let e = alang_check::replay(&cb, "ok", None).err().unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
}

#[test]
fn an_unknown_property_is_not_found() {
    let cb = Codebase::open_in_memory().unwrap();
    let e = alang_check::replay(&cb, "nope", None).err().unwrap();
    assert_eq!(e[0].code, "store.not_found");
}

#[test]
fn a_spec_without_a_definition_has_no_failure() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(spec later : (-> Int Int) (prop p (fn (n) (eq (later n) n))))")
        .unwrap();
    let e = alang_check::replay(&cb, "later/p", None).err().unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
    assert!(e[0].message.contains("no definition"), "{}", e[0].message);
}

#[test]
fn constructor_arguments_are_built_with_the_programs_ids() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (law empty (fn (xs) (match xs ((Nil) true) ((Cons _ _) false))))",
    )
    .unwrap();
    check_all(&mut cb);
    let r = alang_check::replay(&cb, "empty", None).unwrap();
    assert_eq!(
        r.args.iter().map(|v| v.source()).collect::<Vec<_>>(),
        ["(Cons 0 (Nil))"]
    );
    let (mut s, first) = start(&cb, &r);
    assert!(matches!(first.stop, Stop::Paused(_)), "{first:?}");
    assert_eq!(
        s.frames().unwrap()[0].frames[0].locals,
        [("xs".to_string(), "(Cons 0 (Nil))".to_string())]
    );
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("false".into())
    );
}

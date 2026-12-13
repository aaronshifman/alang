//! Replaying a failing check as a paused debug session (debugger spec §2, A19).

use std::sync::Arc;
use std::time::Duration;

use alang_check::val::{Val, args_json};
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
        prog: r.prog.clone(),
        maps: Arc::new(maps),
        config: r.config.clone(),
        idle: IDLE,
        slots: None,
        interrupt: alang_interp::Halt::new(),
        breaks: Vec::new(),
        log: Default::default(),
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
    let recip = cb.eval_context().unwrap().resolver().term("recip").unwrap();
    let imp = r.implementation.unwrap();
    assert_eq!((imp.hash, imp.idx), recip);
    // Naming the spec's current definition is the same replay as the default.
    let d = alang_check::replay(&cb, "recip/agrees", None).unwrap();
    assert_eq!(d.implementation, r.implementation);
    assert_eq!(d.args, r.args);
    assert_eq!(d.fault, r.fault);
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
    assert!(
        e[0].hint.as_deref().is_some_and(|h| h.contains("`ls`")),
        "{e:?}"
    );
}

#[test]
fn a_law_takes_no_implementation() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def small (fn (n) (< n 4)))\n(law all_small (fn (n) (small n)))")
        .unwrap();
    check_all(&mut cb);
    let e = alang_check::replay(&cb, "all_small", Some("small"))
        .err()
        .unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
    assert!(e[0].message.contains("is a law"), "{}", e[0].message);
}

#[test]
fn a_definition_that_does_not_conform_has_no_failure() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def g (fn (n) true))\n\
         (spec g : (-> Int Int) (prop p (fn (n) (eq (g n) n))))",
    )
    .unwrap();
    check_all(&mut cb);
    let e = alang_check::replay(&cb, "g/p", None).err().unwrap();
    assert_eq!(e[0].code, "debug.no_failure");
    assert!(
        e[0].message.contains("does not conform"),
        "{}",
        e[0].message
    );
}

#[test]
fn a_two_input_law_pauses_with_both_inputs_bound() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(law near (fn (a b) (< a (+ b 5))))").unwrap();
    check_all(&mut cb);
    let r = alang_check::replay(&cb, "near", None).unwrap();
    let sources: Vec<String> = r.args.iter().map(|v| v.source()).collect();
    assert_eq!(sources.len(), 2);
    let (mut s, first) = start(&cb, &r);
    let Stop::Paused(l) = &first.stop else {
        panic!("{first:?}")
    };
    assert_eq!(l.render(), "in near: (< a (+ b 5))");
    assert_eq!(
        s.frames().unwrap()[0].frames[0].locals,
        [
            ("a".to_string(), sources[0].clone()),
            ("b".to_string(), sources[1].clone())
        ]
    );
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("false".into())
    );
}

#[test]
fn the_records_own_input_is_replayed_not_the_newest_remembered() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def f (fn (n) n))\n\
         (spec f : (-> Int Int) (prop p (fn (n) (< (f n) 10))))",
    )
    .unwrap();
    check_all(&mut cb);
    let prop = cb.props().unwrap()[0].member;
    // Two failing inputs remembered, 20 the newer.
    let older = cb.counterexamples(prop).unwrap();
    assert_eq!(older.len(), 1);
    cb.remember_counterexample(prop, &args_json(&[Val::Int(20)]))
        .unwrap();
    // Now only the older one fails, and the re-check records it.
    cb.update("f", "(def f (fn (n) (if (eq n 10) 10 0)))")
        .unwrap();
    let results = check_all(&mut cb);
    assert_eq!(results[0].status, Status::Failed, "{results:?}");
    let recorded = results[0].counterexample.clone().unwrap();
    assert_eq!(recorded, ["10"]);
    let r = alang_check::replay(&cb, "f/p", None).unwrap();
    assert_eq!(
        r.args.iter().map(|v| v.source()).collect::<Vec<_>>(),
        recorded
    );
    let (mut s, _) = start(&cb, &r);
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("false".into())
    );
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

#[test]
fn an_interleaving_dependent_failure_replays_under_the_trials_scheduler() {
    // Four tasks race to send; law `first-K` holds when task K sends first, so under any one
    // interleaving three of them fail. Each must fail again on replay: the session's scheduler
    // must make the trial's choices, not ones seeded by the record's input-generator seed.
    let law = |k: u32| {
        let spawns: String = (1..=4)
            .map(|i| format!("(t{i} (spawn (fn () (let ((y (yield))) (send {i} c))) s))"))
            .collect::<Vec<_>>()
            .join(" ");
        format!(
            "(law first-{k} (fn (u) (let ((c (chan 4))) (scope (fn (s) \
             (let ({spawns} (a (await t1)) (b (await t2)) (d (await t3)) (e (await t4))) \
               (match (recv c) ((Some v) (eq v {k})) ((None) false))))))))"
        )
    };
    let mut cb = Codebase::open_in_memory().unwrap();
    let src: Vec<String> = (1..=4).map(law).collect();
    cb.define(&src.join("\n")).unwrap();
    let results = check_all(&mut cb);
    let failed: Vec<&str> = results
        .iter()
        .filter(|r| r.status == Status::Failed)
        .map(|r| r.property.as_str())
        .collect();
    assert_eq!(failed.len(), 3, "{results:?}");
    for name in failed {
        let r = alang_check::replay(&cb, name, None).unwrap();
        let (mut s, _) = start(&cb, &r);
        assert_eq!(
            s.step(Mode::Continue).unwrap().stop,
            Stop::Value("false".into()),
            "{name}"
        );
    }
}

/// A generate-via input (L1 A2) replays: the session builds it by calling `mk-bag` in its
/// entry task, and the paused frame shows the value it built.
#[test]
fn an_opaque_input_replays_through_its_generate_via() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(data (List a) (Nil) (Cons a (List a)))
(def mk-bag (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via mk-bag) (canonical-via bag-items) (Bag (List Int)))
(law empty-bag (fn (b) (match (bag-items b) ((Nil) true) ((Cons _ _) false))))",
    )
    .unwrap();
    let results = check_all(&mut cb);
    assert_eq!(results[0].status, Status::Failed, "{results:?}");
    let r = alang_check::replay(&cb, "empty-bag", None).unwrap();
    assert_eq!(
        r.args.iter().map(|v| v.source()).collect::<Vec<_>>(),
        ["(mk-bag (Cons 0 (Nil)))"]
    );
    let (mut s, first) = start(&cb, &r);
    assert!(matches!(first.stop, Stop::Paused(_)), "{first:?}");
    // Paused frames show the representation (A7, Q2).
    assert_eq!(
        s.frames().unwrap()[0].frames[0].locals,
        [("b".to_string(), "(Bag (Cons 0 (Nil)))".to_string())]
    );
    assert_eq!(
        s.step(Mode::Continue).unwrap().stop,
        Stop::Value("false".into())
    );
}

/// A failure recorded through a generate-via the type no longer has (a twin with another
/// generate-via now ranks first, A1.5): the input cannot be built, so replay says to check again.
/// The move drops the record, so it is planted again, as a check racing the move might leave it.
#[test]
fn a_failure_through_an_old_generate_via_is_not_replayed() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(namespace m)
(def mk (fn (n) (Bag n)))
(def val (fn (x) (match x ((Bag n) n))))
(data Bag (opaque) (generate-via mk) (Bag Int))",
    )
    .unwrap();
    cb.define("(law small (fn (x) (< (m.val x) 3)))").unwrap();
    let results = check_all(&mut cb);
    assert_eq!(results[0].status, Status::Failed, "{results:?}");
    let law = cb
        .current_member(alang_store::Kind::Law, "small")
        .unwrap()
        .unwrap();
    let record = cb.check_record(law, None).unwrap().unwrap();
    assert!(alang_check::replay(&cb, "small", None).is_ok());
    cb.define(
        "(namespace a)\n(def mk (fn (n) (Bag (+ n 0))))\n(data Bag (opaque) (generate-via mk) (Bag Int))",
    )
    .unwrap();
    cb.record_check(&record).unwrap();
    let Err(ds) = alang_check::replay(&cb, "small", None) else {
        panic!("replayed a stale input")
    };
    assert_eq!(ds[0].code, "debug.no_failure", "{ds:?}");
    assert!(
        ds[0]
            .message
            .contains("built through `m.mk`, a generate-via `a.Bag` no longer has"),
        "{}",
        ds[0].message
    );
    assert!(
        ds[0].hint.as_deref().is_some_and(|h| h.contains("check")),
        "{ds:?}"
    );
}

/// A breakpoint spec for `path`, as the front ends build one.
fn brk(cb: &Codebase, id: u32, path: &str) -> alang_interp::debug::BreakSpec {
    let t = cb
        .debug_break_at(&cb.eval_context().unwrap(), path)
        .unwrap_or_else(|d| panic!("{d:#?}"));
    alang_interp::debug::BreakSpec {
        id,
        member: t.member,
        at: t.at,
        node: t.node,
        when: None,
    }
}

#[test]
fn breakpoints_at_a_law_s_and_a_property_s_paths_stop_in_a_replay() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def small (fn (n) (< n 4)))\n(law all_small (fn (n) (if (< n 0) true (small n))))\n\
         (def recip (fn (n) (/ 100 n)))\n\
         (spec recip : (-> Int Int) (prop agrees (fn (n) (eq (recip n) (recip n)))))",
    )
    .unwrap();
    check_all(&mut cb);
    // The law's functions carry its member as their origin: its paths and entry stop.
    let r = alang_check::replay(&cb, "all_small", None).unwrap();
    let (mut s, _) = start(&cb, &r);
    s.set_breaks(vec![brk(&cb, 1, "all_small/body/fn-body/else")])
        .unwrap();
    let at = s.step(Mode::Continue).unwrap();
    let Stop::Paused(l) = &at.stop else {
        panic!("{at:?}")
    };
    assert_eq!(l.render(), "in all_small: (small n)");
    assert_eq!(at.breakpoint.map(|h| h.id), Some(1));
    // So do a spec property's (its first stop is its entry, so break below it).
    let r = alang_check::replay(&cb, "recip/agrees", None).unwrap();
    let (mut s, _) = start(&cb, &r);
    s.set_breaks(vec![brk(&cb, 2, "recip/agrees/body/fn-body/arg[0]")])
        .unwrap();
    let at = s.step(Mode::Continue).unwrap();
    let Stop::Paused(l) = &at.stop else {
        panic!("{at:?}")
    };
    assert_eq!(l.render(), "in recip/agrees: (recip n)");
    assert_eq!(at.breakpoint.map(|h| h.id), Some(2));
}

/// An entry breakpoint on a replayed property names the replay's first stop, which
/// `Session::start`'s step makes: the breakpoint does not label it (B3), and the replay enters
/// the property once, so it does not stop again.
#[test]
fn an_entry_breakpoint_on_a_replayed_property_is_its_unlabelled_first_stop() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def recip (fn (n) (/ 100 n)))\n\
         (spec recip : (-> Int Int) (prop agrees (fn (n) (eq (recip n) (recip n)))))",
    )
    .unwrap();
    check_all(&mut cb);
    let r = alang_check::replay(&cb, "recip/agrees", None).unwrap();
    let entry = brk(&cb, 1, "recip/agrees");
    assert_eq!(entry.at, alang_interp::debug::BreakAt::Entry);
    let (mut s, first) = start(&cb, &r);
    let Stop::Paused(l) = &first.stop else {
        panic!("{first:?}")
    };
    assert_eq!(l.render(), "in recip/agrees: (eq (recip n) (recip n))");
    assert_eq!(first.breakpoint, None);
    s.set_breaks(vec![entry]).unwrap();
    let end = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&end.stop, Stop::Fault { code, .. } if code == "eval.div_by_zero"),
        "{end:?}"
    );
    assert_eq!(end.breakpoint, None);
}

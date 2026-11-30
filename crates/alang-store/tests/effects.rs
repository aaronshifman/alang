use std::path::{Path, PathBuf};

use alang_store::*;
use alang_syntax::Diagnostic;

const LEGACY: &str = include_str!("fixtures/legacy-v0.sql");

fn temp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alang-effects-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// An image in the format before V3, built from the fixture's SQL dump.
fn legacy_image(dir: &Path) -> PathBuf {
    let p = dir.join("old.alang");
    let c = rusqlite::Connection::open(&p).unwrap();
    c.execute_batch(LEGACY).unwrap();
    p
}

fn user_version(p: &Path) -> i64 {
    rusqlite::Connection::open(p)
        .unwrap()
        .query_row("PRAGMA user_version", [], |r| r.get(0))
        .unwrap()
}

#[test]
fn an_old_image_needs_a_rewrite() {
    let d = temp("old");
    let p = legacy_image(&d);
    let e = Codebase::open(&p).err().expect("an old image is refused");
    assert_eq!(e.code, "store.needs_rewrite");
    assert!(
        e.message
            .contains(&format!("format 0, now {}", alang_store::IMAGE_VERSION)),
        "{}",
        e.message
    );
    let h = e.hint.as_deref().unwrap();
    assert!(
        h.contains("alang export") && h.contains("alang import"),
        "{h}"
    );
    assert_eq!(user_version(&p), 0, "refusing changes nothing");
}

#[test]
fn a_new_image_is_stamped_with_the_current_version() {
    let d = temp("new");
    let p = d.join("new.alang");
    Codebase::open(&p).unwrap();
    assert_eq!(user_version(&p), alang_store::IMAGE_VERSION);
    // And it opens again.
    Codebase::open(&p).unwrap();
}

#[test]
fn open_legacy_refuses_an_old_image_without_changing_it() {
    // S1: a format-0 image's sources call builtins in the old argument order, so `alang
    // migrate`'s opener refuses it too, before reading anything.
    let d = temp("legacy");
    let p = legacy_image(&d);
    let before = std::fs::read(&p).unwrap();
    let e = Codebase::open_legacy(&p)
        .err()
        .expect("open_legacy refuses it");
    assert_eq!(e.code, "store.needs_rewrite", "{e:?}");
    assert!(
        e.message
            .contains(&format!("format 0, now {}", alang_store::IMAGE_VERSION)),
        "{}",
        e.message
    );
    assert_eq!(std::fs::read(&p).unwrap(), before);
}

#[test]
fn rows_are_part_of_a_definition_s_hash() {
    let mut a = Codebase::open_in_memory().unwrap();
    let mut b = Codebase::open_in_memory().unwrap();
    let ha = a
        .define("(def f : (-> Int (! [] Int)) (fn (x) x))")
        .unwrap()
        .items[0]
        .hash;
    let hb = b
        .define("(def f : (-> Int (! [io] Int)) (fn (x) x))")
        .unwrap()
        .items[0]
        .hash;
    assert_ne!(ha, hb);
    // The stored type keeps its rows.
    assert_eq!(b.ls("f").unwrap()[0].type_text, "(-> Int (! [io] Int))");
}

#[test]
fn a_caller_whose_row_changes_moves_with_its_callee() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g (fn (x) (f x)))")
        .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (println \"f\"))) (+ x 1))))")
        .unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(up.moved.iter().any(|m| m.name == "g"), "{:?}", up.moved);
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [io exn] Int))");
}

#[test]
fn a_caller_with_a_closed_row_goes_to_todo_when_it_no_longer_checks() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g : (-> Int (! [] Int)) (fn (x) (f x)))")
        .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (println \"f\"))) (+ x 1))))")
        .unwrap();
    let g = up
        .todo
        .iter()
        .find(|t| t.name == "g")
        .expect("g is in todo");
    assert!(g.reason.contains("type.effect_mismatch"), "{}", g.reason);
}

#[test]
fn a_change_beyond_rows_still_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def f (fn (x) (+ x 1)))\n(def g (fn (x) (f x)))")
        .unwrap();
    let up = c.update("f", "(def f (fn (x) (show x)))").unwrap();
    assert!(up.todo.iter().any(|t| t.name == "g"), "{:?}", up.todo);
}

#[test]
fn a_stored_negative_data_type_is_negative_when_loaded() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data Rec (R (-> Rec (! [] Int))))\n(data Stream (S Int (-> Unit (! [] Stream))))")
        .unwrap();
    // A later batch sees the types through the view, rebuilt from the store.
    c.define("(def w (fn (r) (match r ((R g) (g r)))))\n(def hd (fn (s) (match s ((S x _) x))))")
        .unwrap();
    assert_eq!(c.ls("w").unwrap()[0].type_text, "(-> Rec (! [div] Int))");
    assert_eq!(c.ls("hd").unwrap()[0].type_text, "(-> Stream Int)");
}

const CELLS: &str = "(def ints : (Ref Int) (ref 0))\n\
     (def cell : (Ref (-> Int (! [st] Int))) (ref (fn (x) x)))";

#[test]
fn a_caller_moves_with_div_when_its_callee_reads_a_function_from_the_heap() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(CELLS).unwrap();
    c.define("(def f (fn (x) (let ((u (ref-get ints))) (+ x 1))))\n(def g (fn (x) (f x)))")
        .unwrap();
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [st] Int))");
    let up = c
        .update("f", "(def f (fn (x) (let ((u (ref-get cell))) (+ x 1))))")
        .unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(up.moved.iter().any(|m| m.name == "g"), "{:?}", up.moved);
    assert_eq!(c.ls("g").unwrap()[0].type_text, "(-> Int (! [st div] Int))");
}

#[test]
fn a_closed_caller_goes_to_todo_when_its_callee_reads_a_function_from_the_heap() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(CELLS).unwrap();
    c.define(
        "(def f (fn (x) (let ((u (ref-get ints))) (+ x 1))))\n\
         (def g : (-> Int (! [st] Int)) (fn (x) (f x)))",
    )
    .unwrap();
    let up = c
        .update("f", "(def f (fn (x) (let ((u (ref-get cell))) (+ x 1))))")
        .unwrap();
    let g = up
        .todo
        .iter()
        .find(|t| t.name == "g")
        .expect("g is in todo");
    assert!(g.reason.contains("type.effect_mismatch"), "{}", g.reason);
}

fn define_err(c: &mut Codebase, src: &str) -> Diagnostic {
    c.define(src).expect_err("refused").remove(0)
}

#[test]
fn a_property_with_io_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = define_err(
        &mut c,
        "(law loud (fn (x) (let ((u (println \"hi\"))) (eq x x))))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    assert!(d.message.contains("io"), "{}", d.message);
    // The refusal says what to do instead.
    let hint = d.hint.as_deref().unwrap_or_default();
    assert!(hint.contains("pure"), "{hint}");
    assert!(c.ls("loud").unwrap().is_empty());
}

#[test]
fn a_property_reading_the_seed_gets_the_seed_hint() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = define_err(&mut c, "(law lucky (fn (x) (eq (+ x (random-seed)) x)))");
    assert_eq!(d.code, "spec.effectful_property");
    assert_eq!(
        d.hint.as_deref(),
        Some(
            "a property can't read entropy: take the seed as a generated argument, \
             (fn (seed …) …), and pass it to std.random's random-from-seed"
        ),
        "{d:#?}"
    );
    // Inside a nested let, match and lambda too; another io property keeps the general hint.
    let d = define_err(
        &mut c,
        "(law deep (fn (x) (match (Some x) ((Some y) (let ((f (fn (u) (random-seed)))) (eq (f unit) y))) ((None) true))))",
    );
    assert!(
        d.hint.as_deref().unwrap().contains("generated argument"),
        "{d:#?}"
    );
    let d = define_err(
        &mut c,
        "(law loud (fn (x) (let ((u (println \"hi\"))) (eq x x))))",
    );
    assert!(!d.hint.as_deref().unwrap().contains("entropy"), "{d:#?}");
    // Refused for state, not io: a mention of random-seed that never runs keeps the st hint.
    let d = define_err(
        &mut c,
        "(law r (fn (a) (let ((z (array-set! 0 1 a)) (f (fn (v) (random-seed)))) true)))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    assert!(d.message.contains("reaches a generated input"), "{d:#?}");
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.contains("don't mutate a generated input"), "{hint}");
    assert!(!hint.contains("entropy"), "{hint}");
}

#[test]
fn a_spec_property_with_io_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = define_err(
        &mut c,
        "(spec f : (-> Int Int) (prop loud (fn (x) (let ((u (println \"hi\"))) (eq (f x) (f x))))))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    assert_eq!(d.path.as_deref(), Some("f/loud/body"));
}

#[test]
fn a_property_evaluating_an_effectful_caf_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def greeting (let ((u (println \"hi\"))) 1))")
        .unwrap();
    assert_eq!(
        define_err(&mut c, "(law caf (eq greeting greeting))").code,
        "spec.effectful_property"
    );
}

#[test]
fn local_state_is_allowed_but_state_reaching_the_inputs_is_not() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law cell (fn (x) (eq (ref-get (ref x)) x)))")
        .unwrap();
    assert_eq!(
        define_err(
            &mut c,
            "(law arr (fn (a) (eq (array-length a) (array-length a))))"
        )
        .code,
        "spec.effectful_property"
    );
}

#[test]
fn exn_div_and_async_are_allowed_in_properties() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(law divides (fn (x) (eq (/ x 1) x)))\n\
         (def down (fn (n) (if (< n 1) 0 (down (- n 1)))))\n\
         (law loops (fn (x) (eq (down 3) 0)))\n\
         (law conc (fn (x) (eq (scope (fn (s) (await (spawn (fn () x) s)))) x)))",
    )
    .unwrap();
}

#[test]
fn updating_a_law_to_do_io_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law same (fn (x) (eq x x)))").unwrap();
    let ds = c
        .update(
            "same",
            "(law same (fn (x) (let ((u (println \"hi\"))) (eq x x))))",
        )
        .expect_err("refused");
    assert_eq!(ds[0].code, "spec.effectful_property");
}

#[test]
fn an_effectful_implementation_makes_its_spec_a_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (fn (x) (let ((u (println \"f\"))) x)))",
    )
    .unwrap();
    let todo = c.todo().unwrap();
    let f = todo.iter().find(|t| t.name == "f").expect("f is in todo");
    assert_eq!(f.kind, Kind::Term);
    assert!(
        f.reason.starts_with("spec.effectful_property"),
        "{}",
        f.reason
    );
    assert!(f.reason.contains("f/same"), "{}", f.reason);
}

#[test]
fn only_the_properties_that_call_an_effectful_implementation_are_effectful() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop calls (fn (x) (eq (f x) (f x)))) (prop ignores (fn (x) (eq x x))))\n\
         (def f (fn (x) (let ((u (println \"f\"))) x)))",
    )
    .unwrap();
    let props = c.props().unwrap();
    let imps = c.implementations(&props).unwrap();
    let by_name: Vec<(&str, bool)> = props
        .iter()
        .zip(&imps)
        .map(|(p, i)| {
            (
                p.name.as_str(),
                matches!(i, Implementation::Effectful { .. }),
            )
        })
        .collect();
    assert_eq!(by_name, vec![("f/calls", true), ("f/ignores", false)]);
    for p in &props {
        let one = c.implementation(p).unwrap();
        assert_eq!(
            matches!(one, Implementation::Effectful { .. }),
            p.name == "f/calls"
        );
    }
}

#[test]
fn a_pure_implementation_is_checked_as_usual() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (fn (x) (let ((r (ref x))) (ref-get r))))",
    )
    .unwrap();
    let props = c.props().unwrap();
    assert!(matches!(
        c.implementation(&props[0]).unwrap(),
        Implementation::Term(_)
    ));
    assert!(c.todo().unwrap().is_empty());
}

#[test]
fn a_law_whose_helper_gains_io_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def g (fn (x) x))\n(law same (fn (x) (eq (g x) x)))")
        .unwrap();
    let up = c
        .update("g", "(def g (fn (x) (let ((u (println \"g\"))) x)))")
        .unwrap();
    let law = up
        .todo
        .iter()
        .find(|t| t.name == "same")
        .expect("the law is in todo");
    assert!(
        law.reason.contains("spec.effectful_property"),
        "{}",
        law.reason
    );
}

#[test]
fn a_lenient_import_stores_an_effectful_property_with_a_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.set_lenient_import(true);
    c.define("(law loud (fn (x) (let ((u (println \"hi\"))) (eq x x))))")
        .unwrap();
    c.set_lenient_import(false);
    assert_eq!(c.ls("loud").unwrap().len(), 1);
    let todo = c.todo().unwrap();
    let t = todo
        .iter()
        .find(|t| t.name == "loud")
        .expect("loud is in todo");
    assert_eq!(t.kind, Kind::Law);
    assert!(
        t.reason.starts_with("spec.effectful_property"),
        "{}",
        t.reason
    );
}

const SHARED: &str = "(def ints : (Ref Int) (ref 0))\n\
     (def counter (let ((r (ref 0))) (fn (u) (let ((v (ref-set! (+ (ref-get r) u) r))) (ref-get r)))))\n\
     (def tick (fn (x) (+ x (counter 1))))";

#[test]
fn a_property_touching_a_global_ref_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    let d = define_err(
        &mut c,
        "(law bump (fn (x) (let ((u (ref-set! x ints))) (eq (ref-get ints) x))))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    assert!(d.message.contains("`ints`"), "{}", d.message);
    let hint = d.hint.as_deref().unwrap_or_default();
    assert!(hint.contains("inside the property"), "{hint}");
}

#[test]
fn a_property_reaching_a_shared_closure_through_a_helper_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    let d = define_err(&mut c, "(law ticks (fn (x) (eq (tick x) (tick x))))");
    assert_eq!(d.code, "spec.effectful_property");
    assert!(d.message.contains("`counter`"), "{}", d.message);
}

#[test]
fn an_implementation_bumping_a_global_counter_is_effectful() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (fn (x) (tick x)))",
    )
    .unwrap();
    let props = c.props().unwrap();
    let Implementation::Effectful { reason, .. } = c.implementation(&props[0]).unwrap() else {
        panic!("not effectful");
    };
    assert!(reason.contains("`counter`"), "{reason}");
    let todo = c.todo().unwrap();
    assert!(
        todo.iter()
            .any(|t| t.name == "f" && t.reason.starts_with("spec.effectful_property")),
        "{todo:?}"
    );
}

#[test]
fn a_property_with_its_own_ref_and_a_local_allocating_helper_is_allowed() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    c.define(
        "(def fresh (fn (x) (let ((r (ref x))) (ref-get r))))\n\
         (law own (fn (x) (let ((r (ref x))) (eq (ref-get r) (fresh x)))))",
    )
    .unwrap();
    c.define(
        "(spec g : (-> Int Int) (prop same (fn (x) (eq (g x) x))))\n\
         (def g (fn (x) (fresh x)))",
    )
    .unwrap();
    let props = c.props().unwrap();
    let g = props.iter().find(|p| p.name == "g/same").unwrap();
    assert!(matches!(
        c.implementation(g).unwrap(),
        Implementation::Term(_)
    ));
}

#[test]
fn a_law_whose_helper_starts_sharing_state_goes_to_todo() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    c.define("(def h (fn (x) (let ((r (ref x))) (ref-get r))))\n(law same (fn (x) (eq (h x) x)))")
        .unwrap();
    let up = c
        .update("h", "(def h (fn (x) (let ((u (ref-set! x ints))) x)))")
        .unwrap();
    let law = up
        .todo
        .iter()
        .find(|t| t.name == "same")
        .expect("the law is in todo");
    assert!(law.reason.contains("`ints`"), "{}", law.reason);
}

/// The reason an implementation makes the first property of `target`'s spec effectful, or
/// `None` when it does not.
fn effectful_reason(c: &Codebase, target: &str) -> Option<String> {
    let props = c.props().unwrap();
    let p = props
        .iter()
        .find(|p| p.target.as_deref() == Some(target))
        .unwrap();
    let one = c.implementation(p).unwrap();
    let all = c.implementations(std::slice::from_ref(p)).unwrap();
    assert_eq!(all, vec![one.clone()]);
    match one {
        Implementation::Effectful { reason, .. } => Some(reason),
        _ => None,
    }
}

const SAME_F: &str = "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))";

#[test]
fn an_implementation_whose_evaluation_does_io_is_effectful() {
    for body in [
        "(let ((u (println \"x\"))) (fn (x) (+ x 0)))",
        "(let ((t (wall-ms unit))) (fn (x) (+ x 0)))",
    ] {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(&format!("{SAME_F}\n(def f {body})")).unwrap();
        let reason = effectful_reason(&c, "f").unwrap_or_else(|| panic!("{body} is not effectful"));
        assert!(reason.contains("may not do IO"), "{reason}");
    }
}

#[test]
fn an_alias_of_an_io_caf_is_effectful() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!(
        "(def g (let ((u (println \"x\"))) (fn (x) (+ x 0))))\n(def f g)\n{SAME_F}"
    ))
    .unwrap();
    assert!(effectful_reason(&c, "f").is_some());
}

#[test]
fn an_implementation_that_becomes_an_io_caf_through_an_update_is_effectful() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("(def g (fn (x) (+ x 0)))\n(def f g)\n{SAME_F}"))
        .unwrap();
    assert!(effectful_reason(&c, "f").is_none());
    c.update("g", "(def g (let ((u (println \"x\"))) (fn (x) (+ x 0))))")
        .unwrap();
    assert!(effectful_reason(&c, "f").is_some());
    assert!(
        c.todo()
            .unwrap()
            .iter()
            .any(|t| t.name == "f" && t.reason.starts_with("spec.effectful_property"))
    );
}

#[test]
fn state_reaching_an_input_gets_its_own_hint() {
    let mut c = Codebase::open_in_memory().unwrap();
    let d = define_err(
        &mut c,
        "(law arr (fn (a) (eq (array-length a) (array-length a))))",
    );
    let hint = d.hint.unwrap_or_default();
    assert!(hint.contains("don't mutate a generated input"), "{hint}");
    assert!(hint.contains("fresh Array"), "{hint}");
}

#[test]
fn shared_state_is_held_by_a_definition_evaluated_once_per_run() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    let d = define_err(&mut c, "(law ticks (fn (x) (eq (tick x) (tick x))))");
    assert!(
        d.message.contains(
            "reaches state held by `counter`, a top-level definition evaluated once per run"
        ),
        "{}",
        d.message
    );
}

#[test]
fn an_implementation_holding_its_own_ref_is_told_to_move_it_inside() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!(
        "(def f (let ((r (ref 0))) (fn (x) (let ((u (ref-set! x r))) (ref-get r)))))\n{SAME_F}"
    ))
    .unwrap();
    let reason = effectful_reason(&c, "f").expect("effectful");
    assert!(
        reason.contains("move the `(ref …)` inside `f`'s `fn`"),
        "{reason}"
    );
}

#[test]
fn a_global_mutex_is_shared_state() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def lock : (Mutex Int) (mutex 0))").unwrap();
    let d = define_err(
        &mut c,
        "(law locked (fn (x) (eq (with-mutex (fn (v) (Pair (+ v x) v)) lock) (with-mutex (fn (v) (Pair v v)) lock))))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    assert!(d.message.contains("`lock`"), "{}", d.message);
}

#[test]
fn an_effectful_implementation_points_where_define_would() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!(
        "(def f (let ((u (println \"x\"))) (fn (x) (+ x 0))))\n{SAME_F}"
    ))
    .unwrap();
    let reason = effectful_reason(&c, "f").expect("effectful");
    // A property that does the IO itself is refused at define, at the same path.
    let d = define_err(
        &mut c,
        "(spec h : (-> Int Int) (prop same (fn (x) (let ((u (println \"x\"))) (eq (h x) x)))))",
    );
    assert_eq!(d.path.as_deref(), Some("h/same/body"));
    assert!(reason.contains("at f/same/body"), "{reason}");
}

#[test]
fn shared_state_is_found_through_a_recursive_group_and_an_alias_chain() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SHARED).unwrap();
    c.define(
        "(def ev (fn (n) (if (< n 1) (tick 0) (od (- n 1)))))\n\
         (def od (fn (n) (if (< n 1) 1 (ev (- n 1)))))\n\
         (def ints2 ints)\n(def ints3 ints2)",
    )
    .unwrap();
    let d = define_err(&mut c, "(law rec (fn (x) (eq (ev 2) (od 3))))");
    assert!(d.message.contains("`counter`"), "{}", d.message);
    let d = define_err(
        &mut c,
        "(law alias (fn (x) (let ((u (ref-set! x ints3))) (eq x x))))",
    );
    assert!(d.message.contains("`ints`"), "{}", d.message);
    // A pure recursive group is fine.
    c.define(
        "(def ev2 (fn (n) (if (< n 1) true (od2 (- n 1)))))\n\
         (def od2 (fn (n) (if (< n 1) false (ev2 (- n 1)))))\n\
         (law fine (fn (x) (let ((r (ref (ev2 2)))) (ref-get r))))",
    )
    .unwrap();
}

#[test]
fn every_effect_on_a_property_points_at_the_data_field_without_a_row() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(data Box (Box (-> Int Int)))").unwrap();
    let d = define_err(
        &mut c,
        "(law boxed (fn (x) (match (Box (fn (y) y)) ((Box g) (eq (g x) x)))))",
    );
    assert_eq!(d.code, "spec.effectful_property");
    let hint = d.hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("a data field's function type written without ! has every effect: write (! [] T) on the field if it holds pure functions"),
        "{hint}"
    );
}

const LOCKED_NOTE: &str =
    "it is locked: revert the change that brought the effect in, or a human must unlock it";

#[test]
fn a_locked_law_made_effectful_says_it_is_locked() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def h (fn (x) x))\n(law same (fn (x) (eq (h x) x)))")
        .unwrap();
    c.lock("same").unwrap();
    let up = c
        .update("h", "(def h (fn (x) (let ((u (println \"h\"))) x)))")
        .unwrap();
    let t = up.todo.iter().find(|t| t.name == "same").expect("in todo");
    assert!(
        t.reason.starts_with("spec.effectful_property"),
        "{}",
        t.reason
    );
    assert!(t.reason.contains(LOCKED_NOTE), "{}", t.reason);
}

#[test]
fn a_locked_spec_whose_implementation_turns_effectful_says_it_is_locked() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n(def f (fn (x) x))")
        .unwrap();
    c.lock("f").unwrap();
    c.update("f", "(def f (fn (x) (let ((u (println \"f\"))) x)))")
        .unwrap();
    let todo = c.todo().unwrap();
    let t = todo.iter().find(|t| t.name == "f").expect("f is in todo");
    assert!(
        t.reason.starts_with("spec.effectful_property"),
        "{}",
        t.reason
    );
    assert!(t.reason.contains(LOCKED_NOTE), "{}", t.reason);
}

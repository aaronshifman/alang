use alang_store::*;

/// A `main` (by last segment) that performs a user effect is defined with a warning; builtin
/// effects, a handled main and a non-main get none (Q1).
#[test]
fn a_main_that_leaves_a_user_effect_unhandled_warns() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let d = cb
        .define("(effect Walk (step : (-> Unit)))\n(def app.main (fn () (step)))")
        .unwrap();
    assert_eq!(d.warnings.len(), 1, "{:?}", d.warnings);
    assert_eq!(d.warnings[0].code, "effect.main_unhandled");
    assert!(d.warnings[0].message.contains("`app.main` performs Walk"));
    let d = cb
        .define(
            "(def main (fn () (handle (step) (step (k) (k unit)))))\n\
             (def other.main (fn () (print \"hi\")))\n(def helper (fn () (step)))",
        )
        .unwrap();
    assert!(d.warnings.is_empty(), "{:?}", d.warnings);
}

/// `update` warns about a `main` as `define` does: the updated main, and a main that moved
/// because what it calls now performs a user effect (F2 Task 17).
#[test]
fn updating_a_main_to_leave_a_user_effect_unhandled_warns() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let d = cb
        .define("(effect Walk (step : (-> Unit)))\n(def helper (fn () unit))\n(def main (fn () (helper)))")
        .unwrap();
    assert!(d.warnings.is_empty(), "{:?}", d.warnings);
    let u = cb.update("main", "(def main (fn () (step)))").unwrap();
    assert_eq!(u.warnings.len(), 1, "{:?}", u.warnings);
    assert_eq!(u.warnings[0].code, "effect.main_unhandled");
    assert!(u.warnings[0].message.contains("`main` performs Walk"));
    assert!(u.warnings[0].hint.as_deref().unwrap().contains("(handle"));
    let u = cb.update("main", "(def main (fn () (helper)))").unwrap();
    assert!(u.warnings.is_empty(), "{:?}", u.warnings);
    // A dependent main that moves because its callee now performs Walk is warned about too.
    let u = cb.update("helper", "(def helper (fn () (step)))").unwrap();
    assert_eq!(u.warnings.len(), 1, "{:?}", u.warnings);
    assert!(u.warnings[0].message.contains("`main` performs Walk"));
}

/// `update` marks an annotated arrow without `!` whose row came from inference, as `define`
/// does for the same source (F2 Task 17).
#[test]
fn update_reports_an_inferred_effect_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let src = "(def fizz : (-> Int String) (fn (n) (if (eq (% n 3) 0) \"Fizz\" (show n))))";
    let d = cb.define(src).unwrap();
    assert_eq!(d.effects_inferred, ["fizz"]);
    let u = cb
        .update(
            "fizz",
            "(def fizz : (-> Int String) (fn (n) (if (eq (% n 5) 0) \"Buzz\" (show n))))",
        )
        .unwrap();
    assert_eq!(u.effects_inferred, ["fizz"]);
    let u = cb
        .update("fizz", "(def fizz : (-> Int String) (fn (n) (show n)))")
        .unwrap();
    assert!(u.effects_inferred.is_empty(), "{:?}", u.effects_inferred);
}

#[test]
fn a_property_that_performs_a_user_effect_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(effect Ask (ask : (-> Int)))").unwrap();
    let e = cb.define("(law asks (fn (n) (eq (ask) n)))").unwrap_err();
    assert_eq!(e[0].code, "type.unhandled_effect");
    cb.define("(law handled (fn (n) (eq (handle (ask) (ask (k) (k n))) n)))")
        .unwrap();
}

#[test]
fn stored_schemes_keep_their_task_rows() {
    // H24's interim gap: a wrapper's task-row flag survives storing and reloading.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def go (fn (s f) (spawn f s)))").unwrap();
    let cx = cb.eval_context().unwrap();
    assert_eq!(cx.env().globals["go"].task_rows.len(), 1);
    cb.define("(def use (fn (s) (go s (fn () 1))))").unwrap();
    let cx = cb.eval_context().unwrap();
    assert!(cx.env().globals["use"].task_rows.is_empty());
}

#[test]
fn a_data_type_with_a_row_parameter_is_stored_and_reloaded() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data (Handler e) (H (-> Int (! e Int))))")
        .unwrap();
    cb.define("(def mk (fn () (H (fn (x) (+ x 1)))))").unwrap();
    cb.define("(def run (fn (h n) (match h ((H f) (f n)))))")
        .unwrap();
    let cx = cb.eval_context().unwrap();
    let d = cx.env().data("Handler").unwrap();
    assert_eq!(d.row_params, vec![true]);
    assert_eq!(d.ctors[0].scheme.rows, 1);
    let h = cb.view("Handler").unwrap().item;
    let g = cb.data_group(&h.hash).unwrap();
    assert_eq!(g[h.idx as usize].row_params, 0b1);
}

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))";

fn todo_names(cb: &Codebase) -> Vec<(String, String)> {
    cb.todo()
        .unwrap()
        .into_iter()
        .map(|t| (t.name, t.reason))
        .collect()
}

#[test]
fn an_effect_is_defined_viewed_and_listed() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    let v = cb.view("State").unwrap();
    assert_eq!(v.item.kind, Kind::Effect);
    assert_eq!(v.source, STATE);
    let ls = cb.ls("").unwrap();
    assert!(
        ls.iter()
            .any(|i| i.kind == Kind::Effect && i.type_text == "effect (State s)"),
        "{ls:?}"
    );
    cb.define("(def incr (fn () (put (+ (get) 1))))").unwrap();
    assert_eq!(
        cb.view("incr").unwrap().item.type_text,
        "(-> Unit (! [(State Int)] Unit))"
    );
}

#[test]
fn defining_the_same_effect_twice_gives_the_same_hash() {
    let mut a = Codebase::open_in_memory().unwrap();
    let mut b = Codebase::open_in_memory().unwrap();
    a.define(STATE).unwrap();
    b.define(STATE).unwrap();
    assert_eq!(
        a.view("State").unwrap().item.hash,
        b.view("State").unwrap().item.hash
    );
}

#[test]
fn changing_an_effect_rechecks_its_users() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.define("(def run (fn (s) (handle (get) (get (k) (k s)) (put (v k) (k unit)))))")
        .unwrap();
    cb.define("(def incr (fn () (put (+ (get) 1))))").unwrap();
    cb.update(
        "State",
        "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))",
    )
    .unwrap();
    let todo = todo_names(&cb);
    assert!(
        todo.iter()
            .any(|(n, r)| n == "run" && r.contains("type.handler_ops") && r.contains("reset")),
        "{todo:?}"
    );
    // incr still checks and moves to the new effect.
    assert!(!todo.iter().any(|(n, _)| n == "incr"), "{todo:?}");
    let deps: Vec<(Kind, String)> = cb
        .dependencies("incr")
        .unwrap()
        .into_iter()
        .map(|i| (i.kind, i.name))
        .collect();
    assert_eq!(deps, vec![(Kind::Effect, "State".to_string())]);
}

#[test]
fn an_effect_and_its_operations_are_renamed_and_moved_like_a_data_type() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.define("(def incr (fn () (put (+ (get) 1))))").unwrap();
    cb.rename(Kind::Effect, "State", "st.State").unwrap();
    assert!(cb.view("st.State").is_ok());
    // The stored source (full names, as re-checks resolve it); `view` shows short names.
    let src = cb.stored_source(Kind::Term, "incr").unwrap().unwrap();
    assert!(
        src.contains("st.put"),
        "operations move with the effect's namespace: {src}"
    );
    // The rewritten sources still check.
    cb.update("incr", "(def incr (fn () (st.put (+ (st.get) 2))))")
        .unwrap();
    // A namespace move takes the operations along too.
    let moved = cb.rename_namespace("st", "state").unwrap();
    assert!(
        moved.contains(&(Kind::Effect, "st.State".into(), "state.State".into())),
        "{moved:?}"
    );
    let src = cb.stored_source(Kind::Term, "incr").unwrap().unwrap();
    assert!(src.contains("state.put"), "{src}");
    cb.update("incr", "(def incr (fn () (state.put (state.get))))")
        .unwrap();
}

#[test]
fn a_used_effect_has_its_users_as_dependents() {
    // The store has no removal of single names; what one relies on is the dependency edge,
    // which every user of an effect has, as a user of a data type does.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.define("(def incr (fn () (put (+ (get) 1))))").unwrap();
    let users: Vec<(Kind, String)> = cb
        .dependents("State")
        .unwrap()
        .into_iter()
        .map(|i| (i.kind, i.name))
        .collect();
    assert_eq!(users, vec![(Kind::Term, "incr".to_string())]);
}

#[test]
fn notes_attach_to_effects() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.note_add("State", "the classic").unwrap();
    assert_eq!(cb.notes("State").unwrap().len(), 1);
    assert_eq!(cb.view("State").unwrap().item.notes, 1);
    cb.rename(Kind::Effect, "State", "Counter").unwrap();
    assert_eq!(cb.notes("Counter").unwrap().len(), 1);
}

#[test]
fn a_data_type_with_a_row_parameter_and_an_effect_label_is_stored_and_reloaded() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(effect Ask (ask : (-> Int)))\n(data (Handler e) (H (-> Int (! e Int))))")
        .unwrap();
    cb.define("(def mk (fn () (H (fn (x) (+ x (ask))))))")
        .unwrap();
    assert_eq!(
        cb.view("mk").unwrap().item.type_text,
        "(forall (e) (-> Unit (Handler [Ask | e])))"
    ); // H22
}

#[test]
fn types_that_differ_only_in_row_parameters_do_not_share_a_member() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data (A e) (MkA (-> Int (! e Int))))\n(data (B a) (MkB (-> Int a)))")
        .unwrap();
    assert_ne!(
        cb.view("A").unwrap().item.hash,
        cb.view("B").unwrap().item.hash
    );
}

#[test]
fn structurally_identical_effects_share_a_member_and_stay_usable_by_both_names() {
    // Content addressing (as for data): a.Ask and b.Ask with the same operations are one effect.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    assert_eq!(
        cb.view("a.Ask").unwrap().item.hash,
        cb.view("b.Ask").unwrap().item.hash
    );
    cb.define("(def f (fn () (handle (a.ask) (b.ask (k) (k 1)))))")
        .unwrap();
    let effects: Vec<String> = cb
        .ls("")
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Effect)
        .map(|i| i.name)
        .collect();
    assert_eq!(effects, vec!["a.Ask".to_string(), "b.Ask".to_string()]);
}

#[test]
fn an_annotated_row_may_name_an_alias_of_the_effect_it_performs() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(def g : (-> Unit (! [b.Ask] Int)) (fn () (a.ask)))")
        .unwrap();
    // The canonical name (outside library mounts, then the smallest) is shown.
    assert_eq!(
        cb.view("g").unwrap().item.type_text,
        "(-> Unit (! [a.Ask] Int))"
    );
    // Two aliases in one written row are one label.
    cb.define("(def h : (-> Unit (! [a.Ask b.Ask] Int)) (fn () (+ (a.ask) (b.ask))))")
        .unwrap();
}

#[test]
fn two_effects_with_one_hash_used_together_in_one_batch_are_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb
        .define_batches(&[
            "(namespace a)\n(effect Ask (ask : (-> Int)))",
            "(namespace b)\n(effect Ask (ask : (-> Int)))",
            "(def f (fn () (+ (a.ask) (b.ask))))",
        ])
        .unwrap_err();
    assert_eq!(e[0].code, "store.duplicate_effect", "{e:?}");
    assert!(
        e[0].message.contains("a.Ask") && e[0].message.contains("b.Ask"),
        "{}",
        e[0].message
    );
    assert_eq!(
        e[0].hint.as_deref(),
        Some("use one name, or make their operations differ")
    );
    assert!(cb.view("a.Ask").is_err(), "nothing was stored");
}

#[test]
fn effects_and_operations_resolve_in_their_namespace_and_show_short() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace st)\n{STATE}")).unwrap();
    cb.define("(namespace st)\n(def bump (fn () (put (+ (get) 1))))")
        .unwrap();
    assert_eq!(
        cb.stored_source(Kind::Term, "st.bump").unwrap().unwrap(),
        "(def st.bump (fn () (st.put (+ (st.get) 1))))"
    );
    let v = cb.view("st.bump").unwrap();
    assert!(v.source.contains("(put (+ (get) 1))"), "{}", v.source);
    assert_eq!(
        cb.view("st.State").unwrap().source,
        format!("(namespace st)\n{STATE}")
    );
    // A root definition names them in full.
    cb.define("(def g : (-> Unit (! [(st.State Int)] Int)) (fn () (st.get)))")
        .unwrap();
}

const HANDLE_STATE: &str = "(handle (get) (get (k) (k n)) (put (v k) (k unit)))";

#[test]
fn properties_that_handle_an_effect_are_rechecked_when_it_changes() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.define("(def run (fn (n) (+ n 0)))").unwrap();
    cb.define(&format!("(law handled (fn (n) (eq {HANDLE_STATE} n)))"))
        .unwrap();
    cb.define(&format!(
        "(spec run : (-> Int Int) (prop p (fn (n) (eq (run n) {HANDLE_STATE}))))"
    ))
    .unwrap();
    let users: Vec<(Kind, String)> = cb
        .dependents("State")
        .unwrap()
        .into_iter()
        .map(|i| (i.kind, i.name))
        .collect();
    assert_eq!(
        users,
        vec![
            (Kind::Law, "handled".to_string()),
            (Kind::Spec, "run/p".to_string())
        ]
    );
    cb.update(
        "State",
        "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))",
    )
    .unwrap();
    let todo = todo_names(&cb);
    for name in ["handled", "run/p"] {
        assert!(
            todo.iter()
                .any(|(n, r)| n == name && r.contains("type.handler_ops") && r.contains("reset")),
            "{name}: {todo:?}"
        );
    }
}

#[test]
fn renaming_an_effect_in_place_leaves_a_parameter_named_like_an_operation_alone() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STATE).unwrap();
    cb.define("(def run (fn (put) (handle (get) (get (k) (k put)) (put (v k) (k unit)))))")
        .unwrap();
    cb.rename(Kind::Effect, "State", "Counter").unwrap();
    assert!(cb.view("Counter").is_ok());
}

#[test]
fn a_handler_clause_moves_with_its_effect_even_under_a_local_of_the_new_name() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace st)\n{STATE}")).unwrap();
    cb.define("(def g (fn (put) (handle (st.get) (st.get (k) (k put)) (st.put (v k) (k unit)))))")
        .unwrap();
    // `st.put` becomes `put`: the clause names the operation, which no local captures.
    cb.rename(Kind::Effect, "st.State", "State").unwrap();
    let src = cb.stored_source(Kind::Term, "g").unwrap().unwrap();
    assert_eq!(
        src,
        "(def g (fn (put) (handle (get) (get (k) (k put)) (put (v k) (k unit)))))"
    );
    cb.update("g", &src).unwrap();
    // An expression use would be captured, and is refused.
    cb.define("(namespace st)\n(effect Box (take : (-> Int)))")
        .unwrap();
    cb.define("(def h (fn (take) (+ take (st.take))))").unwrap();
    let e = cb.rename(Kind::Effect, "st.Box", "Box").unwrap_err();
    assert_eq!(e[0].code, "store.rename_capture", "{e:?}");
}

#[test]
fn operations_and_laws_share_names_with_definitions() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(law ask (eq 1 1))").unwrap();
    let e = cb.define("(effect Ask (ask : (-> Int)))").unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
    cb.define(STATE).unwrap();
    let e = cb.define("(law get (eq 1 1))").unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
    let e = cb
        .update(
            "State",
            "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (ask : (-> Unit)))",
        )
        .unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
}

#[test]
fn a_law_and_an_operation_of_the_same_name_in_one_batch_are_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb
        .define(&format!("{STATE}\n(law put (eq 1 1))"))
        .unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
    assert!(cb.view("State").is_err(), "nothing was defined");
}

#[test]
fn a_namespaced_law_does_not_clash_with_an_operation_of_another_namespace() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace b)\n{STATE}")).unwrap();
    cb.define("(namespace a)\n(law put (eq 1 1))").unwrap();
    assert!(cb.view("a.put").is_ok());
    assert!(cb.view("b.State").is_ok());
}

#[test]
fn moving_operations_onto_taken_names_is_refused() {
    let setup = |extra: &str| {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(&format!("(namespace st)\n{STATE}")).unwrap();
        cb.define(&format!("(namespace dst)\n{extra}")).unwrap();
        cb
    };
    for extra in [
        "(def put 1)",
        "(effect Spare (get : (-> Int)))",
        "(law put (eq 1 1))",
    ] {
        let mut cb = setup(extra);
        let e = cb
            .rename(Kind::Effect, "st.State", "dst.State")
            .unwrap_err();
        assert_eq!(e[0].code, "store.name_exists", "{extra}: {e:?}");
        let e = cb.rename_namespace("st", "dst").unwrap_err();
        assert_eq!(e[0].code, "store.name_exists", "{extra}: {e:?}");
        assert!(cb.view("st.State").is_ok(), "nothing moved");
    }
}

fn twins(cb: &mut Codebase) {
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
}

#[test]
fn updating_one_twin_leaves_the_other_twins_users_alone() {
    let mut cb = Codebase::open_in_memory().unwrap();
    twins(&mut cb);
    cb.define("(def fa (fn () (a.ask)))\n(def fb (fn () (b.ask)))")
        .unwrap();
    let fb = cb.view("fb").unwrap().item.hash;
    let shared = cb.view("b.Ask").unwrap().item.hash;
    let u = cb
        .update(
            "a.Ask",
            "(effect Ask (ask : (-> Int)) (tell : (-> Int Unit)))",
        )
        .unwrap();
    assert!(u.todo.is_empty(), "{:?}", u.todo);
    assert_eq!(cb.view("b.Ask").unwrap().item.hash, shared);
    assert_ne!(cb.view("a.Ask").unwrap().item.hash, shared);
    assert_eq!(cb.view("fb").unwrap().item.hash, fb);
    assert_eq!(
        cb.view("fb").unwrap().item.type_text,
        "(-> Unit (! [b.Ask] Int))"
    );
    assert!(!u.moved.iter().any(|m| m.name == "fb"), "{:?}", u.moved);
    assert!(u.moved.iter().any(|m| m.name == "fa"), "{:?}", u.moved);
}

#[test]
fn renaming_the_canonical_twin_changes_the_display_but_no_hash() {
    let mut cb = Codebase::open_in_memory().unwrap();
    twins(&mut cb);
    cb.define("(def g (fn () (a.ask)))").unwrap();
    assert_eq!(
        cb.view("g").unwrap().item.type_text,
        "(-> Unit (! [a.Ask] Int))"
    );
    let before: Vec<_> = ["g", "a.Ask", "b.Ask"]
        .iter()
        .map(|n| cb.view(n).unwrap().item.hash)
        .collect();
    cb.rename(Kind::Effect, "a.Ask", "c.Ask").unwrap();
    // `b.Ask` is now the smallest name.
    assert_eq!(
        cb.view("g").unwrap().item.type_text,
        "(-> Unit (! [b.Ask] Int))"
    );
    assert_eq!(
        cb.stored_source(Kind::Term, "g").unwrap().unwrap(),
        "(def g (fn () (c.ask)))"
    );
    let after: Vec<_> = ["g", "c.Ask", "b.Ask"]
        .iter()
        .map(|n| cb.view(n).unwrap().item.hash)
        .collect();
    assert_eq!(before, after);
}

#[test]
fn a_users_twin_of_a_library_effect_is_its_canonical_name() {
    // As for a shared data member (N3's `name_rank`): a name outside every mount wins, though
    // `lib.q.Ask` sorts before `zz.Ask`.
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define("(namespace q)\n(effect Ask (ask : (-> Int)))\n(def f (fn () (ask)))")
        .unwrap();
    let b = dev.pack("q", None, Some("1")).unwrap();
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&b, None, "test").unwrap();
    assert_eq!(
        cb.view("lib.q.f").unwrap().item.type_text,
        "(-> Unit (! [lib.q.Ask] Int))"
    );
    cb.define("(namespace zz)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    assert_eq!(
        cb.view("lib.q.f").unwrap().item.type_text,
        "(-> Unit (! [zz.Ask] Int))"
    );
    cb.define("(def g (fn () (lib.q.ask)))").unwrap();
    assert_eq!(
        cb.view("g").unwrap().item.type_text,
        "(-> Unit (! [zz.Ask] Int))"
    );
}

#[test]
fn aliases_are_one_effect_in_a_data_row_argument() {
    let mut cb = Codebase::open_in_memory().unwrap();
    twins(&mut cb);
    cb.define("(data (Handler e) (H (-> Int (! e Int))))")
        .unwrap();
    cb.define("(def h : (-> Unit (Handler [b.Ask])) (fn () (H (fn (x) (a.ask)))))")
        .unwrap();
    assert_eq!(
        cb.view("h").unwrap().item.type_text,
        "(-> Unit (Handler [a.Ask]))"
    );
}

#[test]
fn aliases_with_different_arguments_in_one_row_are_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(namespace a)\n(effect (S s) (get : (-> s)))")
        .unwrap();
    cb.define("(namespace b)\n(effect (S s) (get : (-> s)))")
        .unwrap();
    let e = cb
        .define("(def f : (-> Unit (! [(a.S Int) (b.S Bool)] Int)) (fn () 1))")
        .unwrap_err();
    assert_eq!(e[0].code, "type.effect_mismatch", "{e:?}");
}

#[test]
fn data_types_and_effects_depend_on_each_other() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(effect Ask (ask : (-> Int)))\n(data D (MkD (-> Int (! [Ask] Int))))")
        .unwrap();
    cb.define("(data Cfg (Cfg Int))\n(effect Read (read : (-> Cfg)))")
        .unwrap();
    let deps = |n: &str| -> Vec<(Kind, String)> {
        cb.dependencies(n)
            .unwrap()
            .into_iter()
            .map(|i| (i.kind, i.name))
            .collect()
    };
    assert_eq!(deps("D"), vec![(Kind::Effect, "Ask".to_string())]);
    assert_eq!(deps("Read"), vec![(Kind::Data, "Cfg".to_string())]);
    let users: Vec<String> = cb
        .dependents("Cfg")
        .unwrap()
        .into_iter()
        .map(|i| i.name)
        .collect();
    assert_eq!(users, vec!["Read".to_string()]);
}

/// An import that needs the effects-first split (a user of both twins) and in which an effect
/// reaches two data twins, a term using the constructors of the larger-named one.
fn split_with_a_data_twin() -> Vec<String> {
    vec![
        "(namespace a)\n(effect Ask (ask : (-> Int)))".into(),
        "(namespace b)\n(effect Ask (ask : (-> Int)))".into(),
        "(def f (fn () (handle (a.ask) (b.ask (k) (k 1)))))".into(),
        STATE.into(),
        "(namespace x)\n(data T (MkT Int))".into(),
        "(namespace x)\n(effect UsesX (usex : (-> T)))".into(),
        "(namespace y)\n(data T (MkT Int))".into(),
        "(namespace y)\n(effect UsesY (usey : (-> T)))".into(),
        "(namespace y)\n(def g (fn () (MkT 1)))".into(),
    ]
}

#[test]
fn an_import_with_a_user_of_both_twins_is_split_and_imports() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let mut texts = split_with_a_data_twin();
    texts.pop();
    let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
    // The ordinary batch refuses it; the import splits it.
    assert_eq!(
        cb.define_batches(&refs).unwrap_err()[0].code,
        "store.duplicate_effect"
    );
    cb.import_batches(&refs).unwrap();
    assert_eq!(
        cb.view("a.Ask").unwrap().item.hash,
        cb.view("b.Ask").unwrap().item.hash
    );
    assert!(cb.view("f").is_ok());
}

#[test]
fn a_split_import_can_use_the_constructors_of_a_data_twin() {
    // H25's old known limit (2) is gone: since N3 the view aliases a data twin's constructors,
    // so after the split the rest can build `y.T` with `y.MkT` though `x.T` is canonical.
    let mut cb = Codebase::open_in_memory().unwrap();
    let texts = split_with_a_data_twin();
    let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
    cb.import_batches(&refs).unwrap();
    assert_eq!(cb.view("y.g").unwrap().item.type_text, "(-> Unit x.T)");
}

#[test]
fn a_split_import_whose_second_batch_fails_leaves_nothing() {
    // One batch checks `h` (two distinct effects), then refuses the twins; split, the second
    // batch sees one effect with two arguments in one row.
    let mut cb = Codebase::open_in_memory().unwrap();
    let groups = cb.group_count().unwrap();
    let texts = [
        "(namespace a)\n(effect (S s) (get : (-> s)))",
        "(namespace b)\n(effect (S s) (get : (-> s)))",
        STATE,
        "(def h : (-> Unit (! [(a.S Int) (b.S Bool)] Int)) (fn () 1))",
    ];
    let e = cb.import_batches(&texts).unwrap_err();
    assert_eq!(e[0].code, "type.effect_mismatch", "{e:?}");
    // And why the import was split.
    let why = e.last().unwrap();
    assert_eq!(why.code, "store.duplicate_effect", "{e:?}");
    assert!(
        why.message.contains("two batches")
            && why.message.contains("a.S")
            && why.message.contains("b.S"),
        "{}",
        why.message
    );
    assert!(cb.view("State").is_err(), "the first batch was undone");
    assert!(cb.view("a.S").is_err());
    assert_eq!(cb.group_count().unwrap(), groups);
    assert!(cb.todo().unwrap().is_empty());
}

#[test]
fn an_import_without_twin_users_is_one_batch_so_data_twins_keep_their_constructors() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let texts = [
        "(namespace a)\n(data T (MkT Int))",
        "(namespace b)\n(data T (MkT Int))",
        "(namespace b)\n(effect E (e : (-> T)))",
        "(namespace b)\n(def g (fn () (MkT 1)))",
    ];
    cb.import_batches(&texts).unwrap();
    assert!(cb.view("b.g").is_ok());
}

const LEGACY_V1: &str = include_str!("fixtures/legacy-v1.sql");

#[test]
fn a_v1_image_needs_a_rewrite() {
    let d = tempfile::Builder::new()
        .prefix("alang-v1-needs-rewrite-")
        .tempdir()
        .unwrap();
    let p = d.path().join("old.alang");
    rusqlite::Connection::open(&p)
        .unwrap()
        .execute_batch(LEGACY_V1)
        .unwrap();
    let before = std::fs::read(&p).unwrap();
    let e = Codebase::open(&p).err().expect("a v1 image is refused");
    assert_eq!(e.code, "store.needs_rewrite");
    let want = format!("format 1, now {}", alang_store::IMAGE_VERSION);
    assert!(e.message.contains(&want), "{}", e.message);
    let h = e.hint.as_deref().unwrap();
    assert!(
        h.contains("alang export") && h.contains("alang import"),
        "{h}"
    );
    let e = Codebase::open_legacy(&p)
        .err()
        .expect("open_legacy refuses it too");
    assert_eq!(e.code, "store.needs_rewrite", "{e:?}");
    assert_eq!(std::fs::read(&p).unwrap(), before, "neither open writes");
}

#[test]
fn a_handle_with_no_clauses_says_handle_is_a_keyword() {
    // An old image's call `(handle s)` to a function named `handle` now parses as a handle.
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb.define("(def f (fn (s) (handle s)))").unwrap_err();
    assert_eq!(e[0].code, "type.handler_ops", "{e:?}");
    let hint = e[0].hint.as_deref().unwrap();
    assert!(hint.contains("keyword since V7"), "{hint}");
}

/// `a.Ask`, and `b.Ask` with a parameter, so the two differ; `u` handles both, and `only_b`
/// uses only `b.Ask`.
fn soon_twins(cb: &mut Codebase) {
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect (Ask p) (ask : (-> Int)))")
        .unwrap();
    assert_ne!(
        cb.view("a.Ask").unwrap().item.hash,
        cb.view("b.Ask").unwrap().item.hash
    );
    cb.define("(def u (fn () (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k 1)))))")
        .unwrap();
    cb.define("(def only-b (fn () (handle (b.ask) (b.ask (k) (k 10)))))")
        .unwrap();
}

#[test]
fn an_update_that_makes_two_effects_twins_sends_their_joint_users_to_todo() {
    // H25: after the update `a.Ask` and `b.Ask` are one effect, so `u`'s inner `b.ask` handler
    // would catch `a.ask` (10, not 1) with an unchanged type. It must not move silently.
    let mut cb = Codebase::open_in_memory().unwrap();
    soon_twins(&mut cb);
    let u_before = cb.view("u").unwrap();
    let only_b = cb.view("only-b").unwrap().item.hash;
    let up = cb.update("b.Ask", "(effect Ask (ask : (-> Int)))").unwrap();
    assert_eq!(
        cb.view("a.Ask").unwrap().item.hash,
        cb.view("b.Ask").unwrap().item.hash
    );
    let t = up
        .todo
        .iter()
        .find(|t| t.name == "u")
        .expect("u is in todo");
    assert!(
        t.reason.starts_with("store.duplicate_effect: ")
            && t.reason.contains("`a.Ask`")
            && t.reason.contains("`b.Ask`"),
        "{}",
        t.reason
    );
    assert!(
        t.reason
            .contains("same effect by content; use one name, or make their operations differ"),
        "{}",
        t.reason
    );
    assert_eq!(
        t.reason.matches("same effect by content").count(),
        1,
        "{}",
        t.reason
    );
    assert!(!up.moved.iter().any(|m| m.name == "u"), "{:?}", up.moved);
    assert!(
        todo_names(&cb)
            .iter()
            .any(|(n, r)| n == "u" && r == &t.reason)
    );
    // `u` keeps its old member, which still tells the two effects apart.
    let u_after = cb.view("u").unwrap();
    assert_eq!(u_after.item.hash, u_before.item.hash);
    assert_eq!(u_after.source, u_before.source);
    // A user of only one of them moves as usual.
    assert!(
        up.moved.iter().any(|m| m.name == "only-b"),
        "{:?}",
        up.moved
    );
    assert!(!up.todo.iter().any(|t| t.name == "only-b"), "{:?}", up.todo);
    assert_ne!(cb.view("only-b").unwrap().item.hash, only_b);
}

#[test]
fn a_property_of_two_effects_that_an_update_makes_twins_goes_to_todo() {
    let mut cb = Codebase::open_in_memory().unwrap();
    soon_twins(&mut cb);
    cb.define(
        "(law nested (fn (n) (eq (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k n))) n)))",
    )
    .unwrap();
    cb.define(
        "(spec only-b : (-> Unit Int) (prop ten (fn (n) (eq (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k n))) n))))",
    )
    .unwrap();
    let up = cb.update("b.Ask", "(effect Ask (ask : (-> Int)))").unwrap();
    for name in ["nested", "only-b/ten"] {
        let t = up
            .todo
            .iter()
            .find(|t| t.name == name && t.kind.is_prop())
            .unwrap_or_else(|| panic!("{name} is in todo: {:?}", up.todo));
        assert!(
            t.reason.starts_with("store.duplicate_effect: "),
            "{name}: {}",
            t.reason
        );
    }
    assert!(
        !up.moved.iter().any(|m| m.name == "nested"),
        "{:?}",
        up.moved
    );
}

#[test]
fn a_joint_user_of_new_twins_stays_in_todo_when_another_dependency_moves() {
    let mut cb = Codebase::open_in_memory().unwrap();
    soon_twins(&mut cb);
    cb.define("(def one (fn () 1))").unwrap();
    cb.update(
        "u",
        "(def u (fn () (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k (one))))))",
    )
    .unwrap();
    let u = cb.view("u").unwrap().item.hash;
    cb.update("b.Ask", "(effect Ask (ask : (-> Int)))").unwrap();
    // The twin's old member is unbound now; the re-check finds it by the name it had.
    let up = cb.update("one", "(def one (fn () 2))").unwrap();
    let t = up
        .todo
        .iter()
        .find(|t| t.name == "u")
        .expect("u stays in todo");
    assert!(
        t.reason.starts_with("store.duplicate_effect: "),
        "{}",
        t.reason
    );
    assert!(!up.moved.iter().any(|m| m.name == "u"), "{:?}", up.moved);
    assert_eq!(cb.view("u").unwrap().item.hash, u);
}

#[test]
fn a_user_of_both_twins_defined_after_they_merged_moves_normally() {
    // It was checked under the merged meaning, so nothing changes for it.
    let mut cb = Codebase::open_in_memory().unwrap();
    twins(&mut cb);
    cb.define("(def one (fn () 1))").unwrap();
    cb.define("(def f (fn () (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k (one))))))")
        .unwrap();
    let up = cb.update("one", "(def one (fn () 2))").unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(up.moved.iter().any(|m| m.name == "f"), "{:?}", up.moved);
}

#[test]
fn an_upgrade_that_makes_a_library_effect_a_users_twin_sends_their_joint_users_to_todo() {
    let lib = |src: &str, v: &str| {
        let mut dev = Codebase::open_in_memory().unwrap();
        dev.define(&format!("(namespace q)\n{src}")).unwrap();
        dev.pack("q", None, Some(v)).unwrap()
    };
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&lib("(effect (Ask p) (ask : (-> Int)))", "1"), None, "test")
        .unwrap();
    cb.define("(namespace zz)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define(
        "(def u (fn () (handle (handle (zz.ask) (lib.q.ask (k) (k 10))) (zz.ask (k) (k 1)))))",
    )
    .unwrap();
    cb.define("(def only-q (fn () (handle (lib.q.ask) (lib.q.ask (k) (k 10)))))")
        .unwrap();
    let u = cb.view("u").unwrap().item.hash;
    let up = cb
        .upgrade(
            "lib.q",
            &lib("(effect Ask (ask : (-> Int)))", "2"),
            "test",
            false,
        )
        .unwrap();
    assert_eq!(
        cb.view("lib.q.Ask").unwrap().item.hash,
        cb.view("zz.Ask").unwrap().item.hash
    );
    let t = up
        .todo
        .iter()
        .find(|t| t.name == "u")
        .expect("u is in todo");
    assert!(
        t.reason
            .contains("store.duplicate_effect: effects `lib.q.Ask` and `zz.Ask`"),
        "{}",
        t.reason
    );
    assert!(!up.moved.iter().any(|m| m.name == "u"), "{:?}", up.moved);
    assert_eq!(cb.view("u").unwrap().item.hash, u);
    assert!(
        up.moved.iter().any(|m| m.name == "only-q"),
        "{:?}",
        up.moved
    );
}

/// A spec whose row variable is only given to a data type's row parameter (`e` in `(Resp e)`,
/// H10) tests its properties at the empty row there, as it does a row's tail: it used to put
/// `Int` there and refuse the spec with `type.kind_mismatch`.
#[test]
fn a_spec_with_a_bare_row_argument_is_tested_at_the_empty_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(data (Body e) (Full Int) (Chunks (-> Unit (! [exn | e] Int))))\n\
         (data (Resp e) (Resp Int (Body e)))",
    )
    .unwrap();
    cb.define(
        "(spec code : (forall (e) (-> (Resp e) (! [] Int))) \
           (prop full (fn (n) (eq (code (Resp n (Full 1))) n))))\n\
         (def code : (forall (e) (-> (Resp e) (! [] Int))) (fn (r) (match r ((Resp c _) c))))\n\
         (spec mk : (forall (e) (-> Int (! [] (Resp e)))) \
           (prop status (fn (n) (eq (code (mk n)) n))))\n\
         (def mk : (forall (e) (-> Int (! [] (Resp e)))) (fn (c) (Resp c (Full 0))))",
    )
    .unwrap();
    // Nested: the row variable is an argument of an argument, in a parameter and a result.
    cb.define("(data (L a) (N) (C a (L a)))").unwrap();
    cb.define(
        "(spec codes : (forall (e) (-> (L (Resp e)) (! [] (L Int)))) \
           (prop one (fn (n) (eq (codes (C (Resp n (Full 1)) (N))) (C n (N))))))\n\
         (def codes : (forall (e) (-> (L (Resp e)) (! [] (L Int)))) \
           (fn (rs) (match rs ((N) (N)) ((C r more) (C (code r) (codes more))))))\n\
         (spec mks : (forall (e) (-> Int (! [] (L (Resp e))))) \
           (prop one (fn (n) (eq (codes (mks n)) (C n (N))))))\n\
         (def mks : (forall (e) (-> Int (! [] (L (Resp e))))) (fn (c) (C (mk c) (N))))",
    )
    .unwrap();
    let props: Vec<String> = cb.props().unwrap().into_iter().map(|p| p.name).collect();
    for p in ["code/full", "mk/status", "codes/one", "mks/one"] {
        assert!(props.iter().any(|n| n == p), "{p}: {props:?}");
    }
    // alang-check's `a_spec_with_a_bare_row_argument_runs_at_the_empty_row` runs these
    // properties (this crate cannot run them: alang-check depends on it).
}

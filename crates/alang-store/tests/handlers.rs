use alang_store::*;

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
    cb.define("(def go (fn (s f) (spawn s f)))").unwrap();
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
fn an_effect_cannot_be_removed_while_used() {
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
    // The canonical name (the smallest live one) is shown.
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
        Some("they are the same effect by content: use one name, or make their operations differ")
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

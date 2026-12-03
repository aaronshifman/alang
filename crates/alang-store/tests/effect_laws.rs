//! Effect laws stored as rows of their effect (V8 §2, AM2).

use alang_store::{Codebase, Kind, LockState};

const STORE_OPS: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))";
const PUT_GET: &str = "(law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))";

fn with_laws(laws: &str) -> String {
    format!("{} {laws})", &STORE_OPS[..STORE_OPS.len() - 1])
}

fn law_rows(cb: &Codebase, prefix: &str) -> Vec<String> {
    cb.ls(prefix)
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Law)
        .map(|i| i.name)
        .collect()
}

#[test]
fn laws_do_not_change_the_effects_hash() {
    let mut a = Codebase::open_in_memory().unwrap();
    a.define(STORE_OPS).unwrap();
    let mut b = Codebase::open_in_memory().unwrap();
    b.define(&with_laws(PUT_GET)).unwrap();
    assert_eq!(
        a.view("Store").unwrap().item.hash,
        b.view("Store").unwrap().item.hash
    );
    assert_eq!(
        a.stored_source(Kind::Effect, "Store").unwrap(),
        b.stored_source(Kind::Effect, "Store").unwrap()
    );
}

#[test]
fn a_law_is_stored_as_a_row_of_its_effect() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let d = cb.define(&with_laws(PUT_GET)).unwrap();
    assert!(
        d.items
            .iter()
            .any(|i| i.kind == Kind::Law && i.name == "Store/put-get"),
        "{d:?}"
    );
    assert_eq!(
        cb.stored_source(Kind::Law, "Store/put-get")
            .unwrap()
            .as_deref(),
        Some("(effect-law Store put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))")
    );
    // Not a runnable property, and nothing to do about it.
    assert!(
        cb.props()
            .unwrap()
            .iter()
            .all(|p| p.name != "Store/put-get")
    );
    assert!(cb.todo().unwrap().is_empty());
    // `ls` lists it, with its type.
    let row = cb
        .ls("Store/")
        .unwrap()
        .into_iter()
        .find(|i| i.name == "Store/put-get")
        .unwrap();
    assert_eq!(row.type_text, "(-> Int Int (! [Store] Bool))");
    // The effect's view shows it back.
    let v = cb.view("Store").unwrap();
    assert!(
        v.source
            .contains("(law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))"),
        "{}",
        v.source
    );
}

#[test]
fn laws_are_shown_in_name_order() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(
        "(law zz (fn (k) (eq (get k) (get k)))) (law aa (fn (k) (eq (get k) (get k))))",
    ))
    .unwrap();
    let src = cb.view("Store").unwrap().source;
    let (aa, zz) = (src.find("(law aa").unwrap(), src.find("(law zz").unwrap());
    assert!(aa < zz, "{src}");
}

#[test]
fn a_law_with_other_effects_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb
        .define(&with_laws(
            "(law noisy (fn (k) (do (println \"x\") (eq (get k) (get k)))))",
        ))
        .unwrap_err();
    assert_eq!(e[0].code, "effect.law_effects");
    assert_eq!(e[0].path.as_deref(), Some("Store/noisy/body"));
    // All or nothing: the effect was not defined either.
    assert!(cb.view("Store").is_err());
}

#[test]
fn a_law_must_take_generatable_inputs() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb
        .define(&with_laws(
            "(law fun (fn (f) (eq (get (f 1)) (get (f 1)))))",
        ))
        .unwrap_err();
    assert_eq!(e[0].code, "check.ungeneratable", "{e:?}");
    assert_eq!(e[0].path.as_deref(), Some("Store/fun/body"));
}

#[test]
fn a_law_may_use_a_function_of_the_same_batch() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{}\n(def same (fn (a b) (eq a b)))",
        with_laws("(law get-get (fn (k) (same (get k) (get k))))")
    ))
    .unwrap();
    assert_eq!(law_rows(&cb, ""), ["Store/get-get"]);
}

#[test]
fn a_law_in_a_namespace_is_named_by_its_effects_full_name() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace geo)\n{}", with_laws(PUT_GET)))
        .unwrap();
    assert_eq!(law_rows(&cb, ""), ["geo.Store/put-get"]);
    let stored = cb
        .stored_source(Kind::Law, "geo.Store/put-get")
        .unwrap()
        .unwrap();
    assert!(
        stored.starts_with("(effect-law geo.Store put-get (fn (k v) (do (geo.put k v)"),
        "{stored}"
    );
    let v = cb.view("geo.Store").unwrap();
    assert!(v.source.starts_with("(namespace geo)\n"), "{}", v.source);
    assert!(
        v.source.contains("(law put-get (fn (k v) (do (put k v)"),
        "{}",
        v.source
    );
}

#[test]
fn a_law_row_is_not_defined_twice() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let e = cb
        .define("(effect-law Store put-get (fn (k) (eq (get k) (get k))))")
        .unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
}

#[test]
fn update_replaces_the_laws_even_when_the_operations_stay() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let hash = cb.view("Store").unwrap().item.hash;
    cb.update(
        "Store",
        &with_laws("(law get-get (fn (k) (eq (get k) (get k))))"),
    )
    .unwrap();
    assert_eq!(law_rows(&cb, "Store/"), ["Store/get-get"]);
    assert_eq!(cb.view("Store").unwrap().item.hash, hash);
    // Dropping every law drops every row.
    cb.update("Store", STORE_OPS).unwrap();
    assert!(law_rows(&cb, "Store/").is_empty());
}

#[test]
fn update_with_new_operations_rechecks_the_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let before = cb.current_member(Kind::Law, "Store/put-get").unwrap();
    let more =
        "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))) (clear : (-> Unit))";
    cb.update("Store", &format!("{more} {PUT_GET})")).unwrap();
    let after = cb.current_member(Kind::Law, "Store/put-get").unwrap();
    assert_ne!(before, after);
    assert!(cb.todo().unwrap().is_empty());
    // A law over a dropped operation refuses the update.
    let e = cb
        .update(
            "Store",
            &with_laws("(law c (fn () (do (clear) (eq (get 0) (None)))))"),
        )
        .unwrap_err();
    assert!(!e.is_empty());
    assert_eq!(law_rows(&cb, "Store/"), ["Store/put-get"]);
}

#[test]
fn a_law_that_stops_checking_goes_to_todo() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{}\n(def same (fn (a b) (eq a b)))",
        with_laws("(law get-get (fn (k) (same (get k) (get k))))")
    ))
    .unwrap();
    let u = cb.update("same", "(def same (fn (a b) 1))").unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Law && t.name == "Store/get-get"),
        "{u:?}"
    );
    // Updating the effect with a law that checks again clears it.
    cb.update(
        "Store",
        &with_laws("(law get-get (fn (k) (eq (get k) (get k))))"),
    )
    .unwrap();
    assert!(cb.todo().unwrap().iter().all(|t| t.name != "Store/get-get"));
}

#[test]
fn a_locked_law_cannot_be_dropped() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    cb.lock("Store/put-get").unwrap();
    let e = cb.update("Store", STORE_OPS).unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    assert!(e[0].message.contains("Store/put-get"), "{e:?}");
    assert_eq!(law_rows(&cb, "Store/"), ["Store/put-get"]);
}

#[test]
fn a_locked_law_cannot_be_changed() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    cb.lock("Store/put-get").unwrap();
    let e = cb
        .update(
            "Store",
            &with_laws("(law put-get (fn (k v) (do (put k v) (eq (get k) (Some k)))))"),
        )
        .unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    // The same law, and a new one beside it, is fine.
    cb.update(
        "Store",
        &with_laws(&format!(
            "{PUT_GET} (law get-get (fn (k) (eq (get k) (get k))))"
        )),
    )
    .unwrap();
    assert_eq!(law_rows(&cb, "Store/"), ["Store/get-get", "Store/put-get"]);
}

#[test]
fn renaming_the_effect_moves_its_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    cb.rename(Kind::Effect, "Store", "Box").unwrap();
    assert!(cb.view("Box").unwrap().source.contains("(law put-get"));
    assert!(cb.ls("Store").unwrap().is_empty());
    assert_eq!(
        cb.stored_source(Kind::Law, "Box/put-get")
            .unwrap()
            .as_deref(),
        Some("(effect-law Box put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))")
    );
}

#[test]
fn an_effect_with_locked_laws_keeps_its_name() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    cb.lock("Store/put-get").unwrap();
    let e = cb.rename(Kind::Effect, "Store", "Box").unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    assert!(
        e[0].message
            .contains("`Store` has locked properties (`Store/put-get`)"),
        "{e:?}"
    );
    assert_eq!(law_rows(&cb, ""), ["Store/put-get"]);
}

#[test]
fn locking_the_effect_locks_its_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(&format!(
        "{PUT_GET} (law get-get (fn (k) (eq (get k) (get k))))"
    )))
    .unwrap();
    let locked: Vec<String> = cb
        .lock("Store")
        .unwrap()
        .into_iter()
        .map(|l| l.name)
        .collect();
    assert_eq!(locked, ["Store/get-get", "Store/put-get"]);
    let e = cb.update("Store", STORE_OPS).unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    assert!(
        e[0].message
            .starts_with("the effect `Store` has locked laws"),
        "{e:?}"
    );
    assert_eq!(cb.unlock("Store").unwrap().len(), 2);
}

#[test]
fn renaming_the_namespace_moves_the_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace geo)\n{}", with_laws(PUT_GET)))
        .unwrap();
    cb.rename_namespace("geo", "shapes").unwrap();
    assert_eq!(law_rows(&cb, ""), ["shapes.Store/put-get"]);
    let v = cb.view("shapes.Store").unwrap();
    assert!(v.source.contains("(law put-get"), "{}", v.source);
}

#[test]
fn a_locked_law_keeps_its_namespace_put() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("(namespace geo)\n{}", with_laws(PUT_GET)))
        .unwrap();
    cb.lock("geo.Store/put-get").unwrap();
    let e = cb.rename_namespace("geo", "shapes").unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    assert!(
        e[0].message.contains("`geo.Store` has locked properties"),
        "{e:?}"
    );
    assert_eq!(law_rows(&cb, ""), ["geo.Store/put-get"]);
}

#[test]
fn an_effect_law_is_updated_through_its_effect() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let e = cb
        .update(
            "Store",
            "(effect-law Store put-get (fn (k) (eq (get k) (get k))))",
        )
        .unwrap_err();
    assert_eq!(e[0].code, "store.not_found", "{e:?}");
    assert!(
        e[0].hint
            .as_deref()
            .unwrap()
            .starts_with("update the effect form to change its laws"),
        "{e:?}"
    );
}

#[test]
fn an_operation_change_drifts_a_locked_law() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    cb.lock("Store/put-get").unwrap();
    // The law's text stays, so the update is allowed; its member moves, so the lock drifts.
    let more =
        "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))) (clear : (-> Unit))";
    cb.update("Store", &format!("{more} {PUT_GET})")).unwrap();
    assert_eq!(
        cb.lock_state(Kind::Law, "Store/put-get").unwrap(),
        Some(LockState::Drifted)
    );
}

#[test]
fn a_type_in_an_operation_moving_rechecks_the_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(data Key (K Int))\n\
         (effect Store (put : (-> Key Int Unit)) (get : (-> Key (Option Int)))\n\
           (law put-get (fn (v) (do (put (K 1) v) (eq (get (K 1)) (Some v))))))",
    )
    .unwrap();
    let before = cb.current_member(Kind::Law, "Store/put-get").unwrap();
    // A new constructor: the law still checks, and is rebound.
    let u = cb.update("Key", "(data Key (K Int) (J Int))").unwrap();
    assert!(
        u.moved
            .iter()
            .any(|m| m.kind == Kind::Law && m.name == "Store/put-get"),
        "{u:?}"
    );
    assert_ne!(
        cb.current_member(Kind::Law, "Store/put-get").unwrap(),
        before
    );
    assert!(cb.todo().unwrap().is_empty());
    // `K` gone: the law no longer checks, and goes to todo.
    let u = cb.update("Key", "(data Key (J Int))").unwrap();
    assert!(
        u.todo
            .iter()
            .any(|t| t.kind == Kind::Law && t.name == "Store/put-get"),
        "{u:?}"
    );
}

#[test]
fn sources_export_the_laws_inside_the_effect() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let srcs = cb.sources().unwrap();
    let effect = srcs.iter().find(|s| s.name == "Store").unwrap();
    assert!(effect.source.contains("(law put-get"), "{}", effect.source);
    assert!(srcs.iter().all(|s| s.name != "Store/put-get"));
}

#[test]
fn an_exported_tree_imports_to_the_same_rows() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "(namespace geo)\n{}\n(def same (fn (a b) (eq a b)))",
        with_laws(&format!(
            "{PUT_GET} (law get-get (fn (k) (same (get k) (get k))))"
        ))
    ))
    .unwrap();
    let srcs = cb.sources().unwrap();
    let texts: Vec<&str> = srcs.iter().map(|s| s.source.as_str()).collect();
    let mut back = Codebase::open_in_memory().unwrap();
    back.import_batches(&texts).unwrap();
    for row in ["geo.Store/get-get", "geo.Store/put-get"] {
        assert_eq!(
            back.current_member(Kind::Law, row).unwrap(),
            cb.current_member(Kind::Law, row).unwrap(),
            "{row}"
        );
    }
    assert_eq!(law_rows(&back, ""), law_rows(&cb, ""));
}

#[test]
fn an_effect_law_row_has_a_source_map() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&with_laws(PUT_GET)).unwrap();
    let m = cb
        .current_member(Kind::Law, "Store/put-get")
        .unwrap()
        .unwrap();
    let map = cb.source_map(&m.hash, m.idx).unwrap();
    assert_eq!(map.path(0).to_string(), "Store/put-get/body");
}

//! Conformance rows: `(conforms H E)` as one law `H/L` per law L of E (V8 §3), kept in step with
//! E's laws.

use alang_store::{Codebase, Kind};

pub const STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
  (law get-get (fn (k) (eq (get k) (get k)))))\n\
(data (List a) (Nil) (Cons a (List a)))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))";

/// The effect form of `STORE` alone, without its list type, helper and handler.
fn effect_only(src: &str) -> &str {
    src.split("\n(data (List").next().unwrap()
}

fn laws(cb: &Codebase) -> Vec<String> {
    let mut v: Vec<String> = cb
        .props()
        .unwrap()
        .into_iter()
        .filter(|p| p.kind == Kind::Law)
        .map(|p| p.name)
        .collect();
    v.sort();
    v
}

#[test]
fn conforms_makes_one_law_per_effect_law() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    assert_eq!(
        laws(&cb),
        ["with-memory-store/get-get", "with-memory-store/put-get"]
    );
    let v = cb.view("with-memory-store/put-get").unwrap();
    assert_eq!(v.source, "(conforms with-memory-store Store put-get)");
    assert!(cb.todo().unwrap().is_empty());
}

#[test]
fn conforms_in_the_same_batch_as_its_effect() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    assert_eq!(laws(&cb).len(), 2);
}

#[test]
fn conforms_to_one_law() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store get-get)")
        .unwrap();
    assert_eq!(laws(&cb), ["with-memory-store/get-get"]);
}

#[test]
fn an_unknown_law_lists_the_effects_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    let e = cb
        .define("(conforms with-memory-store Store put-put)")
        .unwrap_err();
    assert_eq!(e[0].code, "conforms.unknown_law", "{e:?}");
    let hint = e[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("get-get") && hint.contains("put-get"),
        "{hint}"
    );
}

#[test]
fn an_effect_without_laws_has_nothing_to_conform_to() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(effect Ask (ask : (-> Int)))\n(def with-ask (fn (th) (handle (th unit) (ask (k) (k 1)))))",
    )
    .unwrap();
    let e = cb.define("(conforms with-ask Ask)").unwrap_err();
    assert_eq!(e[0].code, "conforms.no_laws");
}

#[test]
fn an_unknown_handler_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    assert!(cb.define("(conforms nobody Store)").is_err());
    assert!(laws(&cb).is_empty());
}

#[test]
fn a_function_that_is_not_a_handler_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    let e = cb.define("(conforms lookup Store)").unwrap_err();
    assert_eq!(e[0].code, "conforms.not_a_handler", "{e:?}");
    assert_eq!(e[0].path.as_deref(), Some("lookup/get-get"));
}

#[test]
fn an_io_handler_is_refused_as_effectful() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define(
        "(def with-io-store (fn (th) (handle (th unit)\n\
        (put (k v resume) (do (println \"put\") (resume unit)))\n\
        (get (k resume) (resume (None))))))",
    )
    .unwrap();
    let e = cb.define("(conforms with-io-store Store)").unwrap_err();
    assert_eq!(e[0].code, "spec.effectful_property", "{e:?}");
}

#[test]
fn conforming_twice_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    let e = cb.define("(conforms with-memory-store Store)").unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
    assert!(e[0].hint.as_deref().unwrap_or_default().contains("update"));
}

#[test]
fn a_new_law_extends_every_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    let ops = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
      (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
      (law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w))))))";
    cb.update("Store", ops).unwrap();
    assert_eq!(
        laws(&cb),
        ["with-memory-store/put-get", "with-memory-store/put-put"]
    );
}

#[test]
fn a_standalone_effect_law_extends_every_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    cb.define(
        "(effect-law Store put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))",
    )
    .unwrap();
    assert_eq!(
        laws(&cb),
        [
            "with-memory-store/get-get",
            "with-memory-store/put-get",
            "with-memory-store/put-put"
        ]
    );
}

#[test]
fn removing_every_law_removes_the_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    cb.update(
        "Store",
        "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))",
    )
    .unwrap();
    assert!(laws(&cb).is_empty());
    assert!(cb.todo().unwrap().is_empty());
}

#[test]
fn a_changed_law_re_elaborates_its_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    let before = cb.view("with-memory-store/get-get").unwrap().item.hash;
    let changed = STORE.replace("(eq (get k) (get k))", "(eq (get k) (get (+ k 0)))");
    cb.update("Store", effect_only(&changed)).unwrap();
    assert_ne!(
        cb.view("with-memory-store/get-get").unwrap().item.hash,
        before
    );
}

#[test]
fn a_conformance_that_stops_elaborating_goes_to_todo() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store)").unwrap();
    // Still laws, but their parameter shadows the handler (`conforms.shadowed`), for a changed
    // law and for a new one: the effect update goes through.
    let changed = STORE.replace(
        "(law get-get (fn (k) (eq (get k) (get k))))",
        "(law get-get (fn (with-memory-store) (eq (get with-memory-store) (get with-memory-store))))\n\
         (law put-put (fn (with-memory-store) (do (put 1 with-memory-store) (eq (get 1) (Some with-memory-store)))))",
    );
    let u = cb.update("Store", effect_only(&changed)).unwrap();
    let mut todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    todo.sort();
    assert_eq!(
        todo,
        ["with-memory-store/get-get", "with-memory-store/put-put"],
        "{:?}",
        u.todo
    );
    assert!(
        u.todo
            .iter()
            .all(|t| t.reason.starts_with("conforms.shadowed")),
        "{:?}",
        u.todo
    );
    // Back to laws it meets: the todo entries go.
    cb.update("Store", effect_only(STORE)).unwrap();
    assert!(cb.todo().unwrap().is_empty(), "{:?}", cb.todo().unwrap());
    assert_eq!(laws(&cb).len(), 2);
}

#[test]
fn a_handler_update_re_elaborates_its_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let before = cb.view("with-memory-store/get-get").unwrap().item.hash;
    let handler = STORE
        .split("\n(def with-memory-store")
        .nth(1)
        .unwrap()
        .replace("(Nil))))", "(Cons (Pair 0 0) (Nil)))))");
    cb.update(
        "with-memory-store",
        &format!("(def with-memory-store{handler}"),
    )
    .unwrap();
    assert_ne!(
        cb.view("with-memory-store/get-get").unwrap().item.hash,
        before
    );
    assert!(cb.todo().unwrap().is_empty());
}

#[test]
fn a_handler_that_stops_handling_goes_to_todo() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let u = cb
        .update(
            "with-memory-store",
            "(def with-memory-store (fn (th) (th unit)))",
        )
        .unwrap();
    let todo: Vec<&str> = u.todo.iter().map(|t| t.name.as_str()).collect();
    assert!(todo.contains(&"with-memory-store/get-get"), "{todo:?}");
}

#[test]
fn update_re_elaborates_a_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(conforms with-memory-store Store get-get)")
        .unwrap();
    cb.update("with-memory-store", "(conforms with-memory-store Store)")
        .unwrap();
    assert_eq!(
        laws(&cb),
        ["with-memory-store/get-get", "with-memory-store/put-get"]
    );
}

#[test]
fn renaming_the_handler_moves_its_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.rename(Kind::Term, "with-memory-store", "mem").unwrap();
    assert_eq!(laws(&cb), ["mem/get-get", "mem/put-get"]);
    assert_eq!(
        cb.view("mem/get-get").unwrap().source,
        "(conforms mem Store get-get)"
    );
}

#[test]
fn renaming_the_effect_rewrites_its_conformances() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.rename(Kind::Effect, "Store", "Kv").unwrap();
    assert_eq!(
        cb.view("with-memory-store/get-get").unwrap().source,
        "(conforms with-memory-store Kv get-get)"
    );
    // And it still follows the renamed effect's laws.
    cb.define(
        "(effect-law Kv put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))",
    )
    .unwrap();
    assert_eq!(laws(&cb).len(), 3);
}

#[test]
fn locking_the_handler_locks_its_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let locked: Vec<String> = cb
        .lock("with-memory-store")
        .unwrap()
        .into_iter()
        .map(|l| l.name)
        .collect();
    assert_eq!(
        locked,
        ["with-memory-store/get-get", "with-memory-store/put-get"]
    );
    let e = cb
        .rename(Kind::Term, "with-memory-store", "mem")
        .unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    // A locked conformance row keeps its law: dropping the law is refused.
    let e = cb
        .update(
            "Store",
            "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))",
        )
        .unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
    assert!(
        e[0].message
            .contains("`with-memory-store` has locked conformance laws"),
        "{e:?}"
    );
}

#[test]
fn two_effects_with_the_same_law_name_clash_on_one_handler() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    cb.define("(effect Ask (ask : (-> Int)) (law get-get (fn () (eq (ask) (ask)))))")
        .unwrap();
    cb.define(
        "(def both (fn (th) (with-memory-store (fn () (handle (th unit) (ask (k) (k 1)))))))",
    )
    .unwrap();
    cb.define("(conforms both Store)").unwrap();
    let e = cb.define("(conforms both Ask)").unwrap_err();
    assert_eq!(e[0].code, "conforms.law_clash", "{e:?}");
    assert!(
        e[0].message
            .contains("`both` conforms to `Store` and `Ask`"),
        "{e:?}"
    );
}

#[test]
fn a_conformance_row_has_a_source_map() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let it = cb.view("with-memory-store/put-get").unwrap().item;
    cb.source_map(&it.hash, it.idx).unwrap();
    let law = cb.view("Store/put-get").unwrap().item;
    cb.source_map(&law.hash, law.idx).unwrap();
}

#[test]
fn a_conformance_is_told_apart_from_other_laws() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n(conforms with-memory-store Store)\n(law plain (fn (x) (eq x x)))"
    ))
    .unwrap();
    let c = cb
        .conformance("with-memory-store/put-get")
        .unwrap()
        .unwrap();
    assert_eq!(
        (c.handler.as_str(), c.effect.as_str(), c.law.as_deref()),
        ("with-memory-store", "Store", Some("put-get"))
    );
    assert!(cb.conformance("plain").unwrap().is_none());
    assert_eq!(cb.conformances().unwrap().len(), 2);
}

#[test]
fn renaming_the_handlers_namespace_moves_its_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(effect_only(STORE)).unwrap();
    let rest = STORE.split_once("\n(data (List").unwrap().1;
    cb.define(&format!(
        "(namespace geo)\n(data (List{rest}\n(conforms with-memory-store Store)"
    ))
    .unwrap();
    assert_eq!(
        laws(&cb),
        [
            "geo.with-memory-store/get-get",
            "geo.with-memory-store/put-get"
        ]
    );
    cb.rename_namespace("geo", "shapes").unwrap();
    assert_eq!(
        laws(&cb),
        [
            "shapes.with-memory-store/get-get",
            "shapes.with-memory-store/put-get"
        ]
    );
    assert_eq!(
        cb.stored_source(Kind::Law, "shapes.with-memory-store/get-get")
            .unwrap()
            .as_deref(),
        Some("(conforms shapes.with-memory-store Store get-get)")
    );
    // Its locked conformance keeps the namespace put.
    cb.lock("shapes.with-memory-store").unwrap();
    let e = cb.rename_namespace("shapes", "geo").unwrap_err();
    assert_eq!(e[0].code, "spec.locked", "{e:?}");
}

#[test]
fn exported_conformances_read_back() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let text: Vec<String> = cb
        .sources()
        .unwrap()
        .into_iter()
        .map(|s| s.source)
        .collect();
    let mut back = Codebase::open_in_memory().unwrap();
    back.define(&text.join("\n"))
        .unwrap_or_else(|d| panic!("{d:#?}\n{}", text.join("\n")));
    assert_eq!(laws(&back), laws(&cb));
    assert_eq!(
        back.view("with-memory-store/put-get").unwrap().item.hash,
        cb.view("with-memory-store/put-get").unwrap().item.hash
    );
}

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

/// `STORE` plus an effect `Ask` with law `ask-ask`, a handler `both` of both effects, and
/// `both`'s conformance to each.
fn both_conforming(cb: &mut Codebase) {
    cb.define(STORE).unwrap();
    cb.define("(effect Ask (ask : (-> Int)) (law ask-ask (fn () (eq (ask) (ask)))))")
        .unwrap();
    cb.define(
        "(def both (fn (th) (with-memory-store (fn () (handle (th unit) (ask (k) (k 1)))))))",
    )
    .unwrap();
    cb.define("(conforms both Store)\n(conforms both Ask)")
        .unwrap();
}

const ASK_WITH_GET_GET: &str = "(effect Ask (ask : (-> Int)) (law ask-ask (fn () (eq (ask) (ask))))\n\
  (law get-get (fn () (eq (ask) (ask)))))";

fn assert_clash_refused(cb: &Codebase, e: &[alang_syntax::Diagnostic]) {
    assert_eq!(e[0].code, "conforms.law_clash", "{e:?}");
    assert_eq!(e[0].hint.as_deref(), Some("rename one of the laws"));
    // Nothing moved: `both/get-get` is still Store's.
    assert_eq!(
        cb.conformance("both/get-get").unwrap().unwrap().effect,
        "Store"
    );
    assert!(cb.view("Ask/get-get").is_err());
}

#[test]
fn a_new_law_that_clashes_with_another_conformance_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    both_conforming(&mut cb);
    let e = cb.update("Ask", ASK_WITH_GET_GET).unwrap_err();
    assert_clash_refused(&cb, &e);
}

#[test]
fn a_standalone_law_that_clashes_with_another_conformance_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    both_conforming(&mut cb);
    let e = cb
        .define("(effect-law Ask get-get (fn () (eq (ask) (ask))))")
        .unwrap_err();
    assert_clash_refused(&cb, &e);
}

#[test]
fn a_clashing_law_is_refused_even_when_the_conformance_is_locked() {
    let mut cb = Codebase::open_in_memory().unwrap();
    both_conforming(&mut cb);
    cb.lock("both").unwrap();
    let e = cb.update("Ask", ASK_WITH_GET_GET).unwrap_err();
    assert_clash_refused(&cb, &e);
}

/// `STORE`'s effect with `law` added.
fn store_plus(law: &str) -> String {
    let ops = effect_only(STORE);
    format!("{}\n  {law})", &ops[..ops.len() - 1])
}

/// A law `with-memory-store` can never conform to: its parameter shadows the handler.
const SHADOWING: &str = "(law put-put (fn (with-memory-store) (do (put 1 with-memory-store) \
  (eq (get 1) (Some with-memory-store)))))";

fn todo_names(cb: &Codebase) -> Vec<String> {
    let mut v: Vec<String> = cb.todo().unwrap().into_iter().map(|t| t.name).collect();
    v.sort();
    v
}

#[test]
fn renaming_the_handler_moves_a_pending_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.update("Store", &store_plus(SHADOWING)).unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    cb.rename(Kind::Term, "with-memory-store", "mem").unwrap();
    assert_eq!(todo_names(&cb), ["mem/put-put"]);
}

#[test]
fn a_pending_conformance_keeps_the_claim_until_the_law_is_fixed() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let ops = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))";
    // Both laws dropped, a failing one added: no row is left, only the todo entry.
    cb.update("Store", &format!("{ops}\n  {SHADOWING})"))
        .unwrap();
    assert!(laws(&cb).is_empty());
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    let fixed = SHADOWING.replace("with-memory-store", "v");
    cb.update("Store", &format!("{ops}\n  {fixed})")).unwrap();
    assert_eq!(laws(&cb), ["with-memory-store/put-put"]);
    assert!(todo_names(&cb).is_empty());
}

#[test]
fn updating_the_handler_retries_a_pending_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let handler = format!(
        "(def with-memory-store{}",
        STORE.split("\n(def with-memory-store").nth(1).unwrap()
    );
    let noisy = handler.replace(
        "(fn (s) ((resume unit) (Cons (Pair k v) s)))",
        "(fn (s) (do (println \"put\") ((resume unit) (Cons (Pair k v) s))))",
    );
    cb.update("with-memory-store", &noisy).unwrap();
    // The new law's row fails like the others, but was never bound.
    cb.update(
        "Store",
        &store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))"),
    )
    .unwrap();
    assert!(todo_names(&cb).contains(&"with-memory-store/put-put".to_string()));
    cb.update("with-memory-store", &handler).unwrap();
    assert_eq!(
        laws(&cb),
        [
            "with-memory-store/get-get",
            "with-memory-store/put-get",
            "with-memory-store/put-put"
        ]
    );
    assert!(todo_names(&cb).is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn syncing_one_effect_keeps_another_effects_pending_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    both_conforming(&mut cb);
    cb.update(
        "Ask",
        "(effect Ask (ask : (-> Int)) (law ask-ask (fn () (eq (ask) (ask))))\n\
         (law ask-sh (fn (both) (eq (ask) (ask)))))",
    )
    .unwrap();
    assert_eq!(todo_names(&cb), ["both/ask-sh"]);
    cb.update(
        "Store",
        &store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))"),
    )
    .unwrap();
    assert_eq!(todo_names(&cb), ["both/ask-sh"]);
    assert!(laws(&cb).contains(&"both/put-put".to_string()));
}

#[test]
fn a_conformance_and_a_law_of_one_batch_may_not_share_a_name() {
    for order in [
        "(conforms with-memory-store Store)\n(law with-memory-store/put-get (fn (x) (eq x x)))",
        "(law with-memory-store/put-get (fn (x) (eq x x)))\n(conforms with-memory-store Store)",
    ] {
        let mut cb = Codebase::open_in_memory().unwrap();
        let e = cb.define(&format!("{STORE}\n{order}")).unwrap_err();
        assert_eq!(e[0].code, "store.name_exists", "{e:?}");
        assert!(laws(&cb).is_empty());
    }
}

#[test]
fn a_conformance_twice_in_one_batch_says_so() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let e = cb
        .define(&format!(
            "{STORE}\n(conforms with-memory-store Store)\n(conforms with-memory-store Store)"
        ))
        .unwrap_err();
    assert_eq!(e[0].code, "store.name_exists", "{e:?}");
    assert!(e[0].message.contains("in the batch"), "{e:?}");
}

#[test]
fn another_effects_law_of_the_same_name_leaves_a_pending_conformance_alone() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.update("Store", &store_plus(SHADOWING)).unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    // `Ask` gains, then drops, a law `put-put`: `with-memory-store` never conformed to it.
    cb.define("(effect Ask (ask : (-> Int)) (law same (fn () (eq (ask) (ask)))))")
        .unwrap();
    cb.update(
        "Ask",
        "(effect Ask (ask : (-> Int)) (law same (fn () (eq (ask) (ask))))\n\
         (law put-put (fn () (eq (ask) (ask)))))",
    )
    .unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    cb.update(
        "Ask",
        "(effect Ask (ask : (-> Int)) (law same (fn () (eq (ask) (ask)))))",
    )
    .unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    assert!(
        cb.conformances()
            .unwrap()
            .iter()
            .all(|(_, c)| c.effect == "Store")
    );
    // Still Store's: fixing Store's law binds it.
    let fixed = SHADOWING.replace("with-memory-store", "v");
    cb.update("Store", &store_plus(&fixed)).unwrap();
    assert!(todo_names(&cb).is_empty(), "{:?}", cb.todo().unwrap());
    assert_eq!(
        cb.conformance("with-memory-store/put-put")
            .unwrap()
            .unwrap()
            .effect,
        "Store"
    );
}

/// `STORE` with `with-memory-store` doing IO in `put` (so none of its conformance rows
/// prepares), then a new law `put-put`, whose row is left pending.
fn noisy_with_pending(cb: &mut Codebase) -> String {
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let handler = format!(
        "(def with-memory-store{}",
        STORE.split("\n(def with-memory-store").nth(1).unwrap()
    );
    let noisy = handler.replace(
        "(fn (s) ((resume unit) (Cons (Pair k v) s)))",
        "(fn (s) (do (println \"put\") ((resume unit) (Cons (Pair k v) s))))",
    );
    cb.update("with-memory-store", &noisy).unwrap();
    cb.update(
        "Store",
        &store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))"),
    )
    .unwrap();
    assert!(todo_names(cb).contains(&"with-memory-store/put-put".to_string()));
    handler
}

#[test]
fn a_retried_conformance_whose_name_is_taken_stays_pending() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let handler = noisy_with_pending(&mut cb);
    cb.define("(spec with-memory-store : (-> (-> Unit Int) Int) (prop put-put (fn () true)))")
        .unwrap();
    cb.update("with-memory-store", &handler).unwrap();
    let t = cb
        .todo()
        .unwrap()
        .into_iter()
        .find(|t| t.kind == Kind::Law && t.name == "with-memory-store/put-put")
        .expect("still pending");
    assert!(
        t.reason
            .contains("a spec property named `with-memory-store/put-put` exists"),
        "{t:?}"
    );
    assert!(
        cb.conformance("with-memory-store/put-put")
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_handler_moved_through_a_dependency_retries_its_pending_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    // `touch` reaches `cell`, state a top-level definition holds: every conformance row of a
    // handler calling it is refused, and the new law's row is left pending.
    cb.define("(def cell : (Ref Int) (ref 0))\n(def touch (fn (x) (do (ref-get cell) x)))")
        .unwrap();
    let handler = format!(
        "(def with-memory-store{}",
        STORE.split("\n(def with-memory-store").nth(1).unwrap()
    );
    let touching = handler.replace("(Cons (Pair k v) s)", "(Cons (Pair k (touch v)) s)");
    cb.update("with-memory-store", &touching).unwrap();
    cb.update(
        "Store",
        &store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))"),
    )
    .unwrap();
    assert!(todo_names(&cb).contains(&"with-memory-store/put-put".to_string()));
    // Same type, its own state: `with-memory-store` moves through it and now conforms.
    cb.update("touch", "(def touch (fn (x) (do (ref-get (ref 0)) x)))")
        .unwrap();
    assert_eq!(
        laws(&cb),
        [
            "with-memory-store/get-get",
            "with-memory-store/put-get",
            "with-memory-store/put-put"
        ]
    );
    // (The two old rows still wait in todo on the member they were stale at, as any property
    // that failed a re-check does.)
    assert!(
        !todo_names(&cb).contains(&"with-memory-store/put-put".to_string()),
        "{:?}",
        cb.todo().unwrap()
    );
}

#[test]
fn an_effect_update_that_drops_a_pending_law_does_not_bind_its_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let handler = noisy_with_pending(&mut cb);
    // A spec property holds the name while the handler is fixed; dropping the property frees it,
    // and the row stays pending.
    cb.define("(spec with-memory-store : (-> (-> Unit Int) Int) (prop put-put (fn () true)))")
        .unwrap();
    cb.update("with-memory-store", &handler).unwrap();
    cb.update(
        "with-memory-store",
        "(spec with-memory-store : (-> (-> Unit Int) Int) (prop other (fn () true)))",
    )
    .unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    // New key types move the handler, and the update drops `put-put`: its pending row is not
    // retried (bound against the old law, then unbound by the sync).
    let u = cb
        .update(
            "Store",
            "(effect Store (put : (-> String Int Unit)) (get : (-> String (Option Int)))\n\
             (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
             (law get-get (fn (k) (eq (get k) (get k)))))",
        )
        .unwrap();
    assert!(u.moved.iter().any(|m| m.name == "with-memory-store"));
    assert!(
        !u.moved
            .iter()
            .any(|m| m.name == "with-memory-store/put-put"),
        "{:?}",
        u.moved
    );
    assert_eq!(
        laws(&cb),
        ["with-memory-store/get-get", "with-memory-store/put-get"]
    );
    assert!(todo_names(&cb).is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn an_effect_update_reports_no_row_of_a_dropped_law() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.update(
        "Store",
        &store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))"),
    )
    .unwrap();
    assert!(laws(&cb).contains(&"with-memory-store/put-put".to_string()));
    // New key types move every row (propagation rebinds them), and `put-put` is dropped.
    let u = cb
        .update(
            "Store",
            "(effect Store (put : (-> String Int Unit)) (get : (-> String (Option Int)))\n\
             (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
             (law get-get (fn (k) (eq (get k) (get k)))))",
        )
        .unwrap();
    for gone in ["Store/put-put", "with-memory-store/put-put"] {
        assert!(!u.moved.iter().any(|m| m.name == gone), "{:?}", u.moved);
        assert!(!u.todo.iter().any(|t| t.name == gone), "{:?}", u.todo);
    }
    assert!(
        u.moved.iter().any(|m| m.name == "Store/put-get"),
        "{:?}",
        u.moved
    );
}

#[test]
fn an_unhandled_effect_hints_at_a_conforming_handler() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let e = cb
        .define("(law bare (fn (k) (eq (get k) (get k))))")
        .unwrap_err();
    assert_eq!(e[0].code, "type.unhandled_effect");
    let hint = e[0].hint.as_deref().unwrap();
    assert!(hint.contains("with-memory-store"), "{hint}");
    assert!(hint.contains("(with-memory-store (fn () …))"), "{hint}");
}

#[test]
fn a_handler_whose_conformance_waits_in_todo_is_no_model() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    cb.update("Store", &store_plus(SHADOWING)).unwrap();
    assert_eq!(todo_names(&cb), ["with-memory-store/put-put"]);
    let e = cb
        .define("(law bare (fn (k) (eq (get k) (get k))))")
        .unwrap_err();
    assert_eq!(e[0].code, "type.unhandled_effect");
    let hint = e[0].hint.as_deref().unwrap();
    assert!(!hint.contains("with-memory-store"), "{hint}");
}

#[test]
fn each_unhandled_effect_gets_its_own_hint() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n(conforms with-memory-store Store)\n(effect Log (note : (-> Int Unit)))"
    ))
    .unwrap();
    let e = cb
        .define("(law both (fn (k) (do (note k) (eq (get k) (get k)))))")
        .unwrap_err();
    assert_eq!(e[0].code, "type.unhandled_effect");
    assert!(e[0].message.contains("performs Log, Store"), "{e:?}");
    assert_eq!(
        e[0].hint.as_deref().unwrap(),
        "handle `Log` inside the property with (handle …); run it under `with-memory-store`, a \
         model handler that conforms to `Store`: (with-memory-store (fn () …))"
    );
}

#[test]
fn a_library_carries_effect_laws_and_conformances() {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(&format!(
        "(namespace geo)\n{STORE}\n(conforms with-memory-store Store)"
    ))
    .unwrap();
    let b = dev.pack("geo", None, Some("1")).unwrap();
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&b, None, "test").unwrap();
    for row in [
        "lib.geo.Store/put-get",
        "lib.geo.Store/get-get",
        "lib.geo.with-memory-store/put-get",
        "lib.geo.with-memory-store/get-get",
    ] {
        let v = cb.view(row).unwrap();
        assert_eq!(v.item.kind, Kind::Law, "{row}");
        let local = row.strip_prefix("lib.").unwrap();
        assert_eq!(v.item.hash, dev.view(local).unwrap().item.hash, "{row}");
    }
    assert_eq!(
        cb.view("lib.geo.with-memory-store/put-get").unwrap().source,
        "(namespace lib.geo)\n(conforms with-memory-store Store put-get)"
    );
    assert!(cb.todo().unwrap().is_empty());
}

/// A std stand-in mounted at `lib.std`: an `Fs` effect in `std.fs` and its `with-real-fs`.
fn with_mini_std() -> Codebase {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(
        "(namespace std.fs)\n(effect Fs (fs-read : (-> String String)))\n\
         (def with-real-fs (fn (th) (handle (th unit) (fs-read (p k) (k p)))))",
    )
    .unwrap();
    let b = dev.pack("std", Some("std"), Some("0.10.0")).unwrap();
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&b, None, "test").unwrap();
    cb
}

#[test]
fn a_main_leaving_only_std_fs_unhandled_is_not_warned_about() {
    let mut cb = with_mini_std();
    let d = cb
        .define("(def main (fn () (let ((s (lib.std.fs.fs-read \"p\"))) unit)))")
        .unwrap();
    assert!(d.warnings.is_empty(), "{:?}", d.warnings);
    assert_eq!(
        cb.eval_context()
            .unwrap()
            .edge_handler(&["lib.std.fs.Fs".to_string()]),
        Some("lib.std.fs.with-real-fs".to_string())
    );
}

#[test]
fn a_main_leaving_std_fs_and_another_effect_unhandled_is_warned_about() {
    let mut cb = with_mini_std();
    let d = cb
        .define(
            "(effect Ask (ask : (-> Int)))\n\
             (def main (fn () (let ((s (lib.std.fs.fs-read \"p\")) (n (ask))) unit)))",
        )
        .unwrap();
    let codes: Vec<&str> = d.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["effect.main_unhandled"], "{:?}", d.warnings);
    assert!(d.warnings[0].message.contains("Ask"), "{:?}", d.warnings);
    let hint = d.warnings[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("Fs alone is handled here by with-real-fs"),
        "{hint}"
    );
}

#[test]
fn an_fs_effect_outside_std_is_not_handled_at_the_edge() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let d = cb
        .define(
            "(namespace std.fs)\n(effect Fs (fs-read : (-> String String)))\n\
             (def with-real-fs (fn (th) (handle (th unit) (fs-read (p k) (k p)))))\n\
             (def main (fn () (let ((s (fs-read \"p\"))) unit)))",
        )
        .unwrap();
    let codes: Vec<&str> = d.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["effect.main_unhandled"], "{:?}", d.warnings);
    let cx = cb.eval_context().unwrap();
    assert_eq!(cx.edge_handler(&["std.fs.Fs".to_string()]), None);
}

/// `check_edge_expr` of `src` (resolved with no directives) in `cb`.
fn check_edge(cb: &Codebase, src: &str) -> Result<(), Vec<alang_syntax::Diagnostic>> {
    let cx = cb.eval_context().unwrap();
    let e = alang_syntax::parse_expr(src).unwrap();
    let e = cx.resolve_expr(&Default::default(), &e)?;
    cx.check_edge_expr(&e).map(|_| ())
}

#[test]
fn an_expression_leaving_only_std_fs_checks_at_the_edge() {
    let cb = with_mini_std();
    check_edge(&cb, "(lib.std.fs.fs-read \"p\")").unwrap();
}

#[test]
fn std_fs_with_another_effect_is_refused_with_a_hint_about_with_real_fs() {
    let mut cb = with_mini_std();
    cb.define("(effect Ask (ask : (-> Int)))").unwrap();
    let ds = check_edge(&cb, "(let ((n (ask))) (lib.std.fs.fs-read \"p\"))").unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(
        hint.starts_with("wrap the expression in (handle …)")
            && hint.contains("Fs alone is handled here by with-real-fs")
            && hint.contains("(with-real-fs (fn () …)) yourself"),
        "{hint}"
    );
    // Without Fs, the hint is the checker's alone.
    let ds = check_edge(&cb, "(ask)").unwrap_err();
    assert!(
        !ds[0].hint.as_deref().unwrap().contains("with-real-fs"),
        "{ds:#?}"
    );
}

#[test]
fn a_user_effect_with_std_fs_operations_is_not_handled_at_the_edge() {
    let mut cb = with_mini_std();
    cb.define("(namespace my)\n(effect MyFs (fs-read : (-> String String)))")
        .unwrap();
    // The same operations make the same effect: std's Fs now shows under the user's name.
    assert_eq!(
        cb.view("my.MyFs").unwrap().item.hash,
        cb.view("lib.std.fs.Fs").unwrap().item.hash
    );
    let cx = cb.eval_context().unwrap();
    assert_eq!(cx.edge_handler(&["my.MyFs".to_string()]), None);
    let ds = check_edge(&cb, "(let ((s (my.fs-read \"p\"))) s)").unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    assert_eq!(
        ds[0].path.as_ref().map(|p| p.to_string()).as_deref(),
        Some("expr"),
        "{ds:#?}"
    );
    let d = cb
        .define("(def main (fn () (let ((s (my.fs-read \"p\"))) unit)))")
        .unwrap();
    let codes: Vec<&str> = d.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, ["effect.main_unhandled"], "{:?}", d.warnings);
}

#[test]
fn a_caf_leaving_only_std_fs_is_still_refused() {
    let mut cb = with_mini_std();
    let ds = cb
        .define("(def contents (lib.std.fs.fs-read \"p\"))")
        .unwrap_err();
    assert!(
        ds.iter().any(|d| d.code == "type.unhandled_effect"),
        "{ds:#?}"
    );
}

#[test]
fn a_property_leaving_only_std_fs_is_still_refused() {
    let mut cb = with_mini_std();
    let ds = cb
        .define("(law reads (fn (s) (eq (lib.std.fs.fs-read s) s)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
}

/// `geo` at `version` with its `Store` effect written as `effect`, packed.
fn geo(effect: &str, version: &str) -> alang_store::Bundle {
    let mut dev = Codebase::open_in_memory().unwrap();
    dev.define(&format!("(namespace geo)\n{effect}")).unwrap();
    dev.pack("geo", None, Some(version)).unwrap()
}

/// A codebase with `geo` 1 (Store's two laws) installed and the user's `my-store` conforming
/// to `lib.geo.Store`.
fn user_of_geo() -> Codebase {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&geo(effect_only(STORE), "1"), None, "test")
        .unwrap();
    cb.define(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
         (def my-store (fn (th) ((handle (th unit)\n\
           (lib.geo.put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
           (lib.geo.get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
           (return (x) (fn (s) x))) (Nil))))\n\
         (conforms my-store lib.geo.Store)",
    )
    .unwrap();
    assert_eq!(laws(&cb), ["my-store/get-get", "my-store/put-get"]);
    cb
}

/// Store with `put-get` written the other way round.
fn store_put_get_flipped() -> String {
    effect_only(STORE).replace("(eq (get k) (Some v))", "(eq (Some v) (get k))")
}

#[test]
fn a_library_upgrade_adding_a_law_gives_its_conformances_the_row() {
    let mut cb = user_of_geo();
    let v2 =
        store_plus("(law put-put (fn (k v w) (do (put k v) (put k w) (eq (get k) (Some w)))))");
    cb.upgrade("lib.geo", &geo(&v2, "2"), "test", false)
        .unwrap();
    assert_eq!(
        laws(&cb),
        ["my-store/get-get", "my-store/put-get", "my-store/put-put"]
    );
    assert!(cb.todo().unwrap().is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn a_library_upgrade_changing_a_law_re_elaborates_its_conformances() {
    let mut cb = user_of_geo();
    let before = cb.view("my-store/put-get").unwrap().item.hash;
    let kept = cb.view("my-store/get-get").unwrap().item.hash;
    cb.upgrade(
        "lib.geo",
        &geo(&store_put_get_flipped(), "2"),
        "test",
        false,
    )
    .unwrap();
    assert_ne!(cb.view("my-store/put-get").unwrap().item.hash, before);
    assert_eq!(cb.view("my-store/get-get").unwrap().item.hash, kept);
    assert!(cb.todo().unwrap().is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn a_library_upgrade_dropping_every_law_removes_its_conformance_rows() {
    let mut cb = user_of_geo();
    let v2 = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))";
    cb.upgrade("lib.geo", &geo(v2, "2"), "test", false).unwrap();
    assert!(laws(&cb).is_empty(), "{:?}", laws(&cb));
    assert!(cb.todo().unwrap().is_empty(), "{:?}", cb.todo().unwrap());
}

#[test]
fn a_locked_conformance_row_drifts_when_a_library_upgrade_changes_its_law() {
    let mut cb = user_of_geo();
    cb.lock("my-store/put-get").unwrap();
    cb.upgrade(
        "lib.geo",
        &geo(&store_put_get_flipped(), "2"),
        "test",
        false,
    )
    .unwrap();
    assert_eq!(
        cb.lock_state(Kind::Law, "my-store/put-get").unwrap(),
        Some(alang_store::LockState::Drifted)
    );
    let drift: Vec<String> = cb
        .todo()
        .unwrap()
        .into_iter()
        .filter(|t| t.reason.starts_with("spec.locked_drift"))
        .map(|t| t.name)
        .collect();
    assert_eq!(drift, ["my-store/put-get"]);
}

#[test]
fn a_locked_conformance_row_drifts_when_a_library_upgrade_drops_its_law() {
    let mut cb = user_of_geo();
    cb.lock("my-store/put-get").unwrap();
    let v2 = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))";
    cb.upgrade("lib.geo", &geo(v2, "2"), "test", false).unwrap();
    assert!(laws(&cb).is_empty(), "{:?}", laws(&cb));
    assert_eq!(
        cb.lock_state(Kind::Law, "my-store/put-get").unwrap(),
        Some(alang_store::LockState::Drifted)
    );
}

#[test]
fn reinstalling_a_library_without_laws_removes_its_conformance_rows() {
    let mut cb = user_of_geo();
    cb.remove_lib("lib.geo", true).unwrap();
    let v2 = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))";
    cb.install(&geo(v2, "2"), None, "test").unwrap();
    assert!(laws(&cb).is_empty(), "{:?}", laws(&cb));
    let todo: Vec<String> = cb.todo().unwrap().into_iter().map(|t| t.name).collect();
    assert!(!todo.iter().any(|n| n.starts_with("my-store/")), "{todo:?}");
}

#![allow(clippy::result_large_err)]

use alang_syntax::{parse_expr, parse_program};
use alang_types::{Env, check_effect_law, check_program, elaborate_conformance, property_effects};

// `List` is std's, not the prelude's: declared here.
const STORE: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))\n\
(def with-io-store (fn (th) (handle (th unit)\n\
   (put (k v resume) (let ((u (println \"put\"))) (resume unit)))\n\
   (get (k resume) (resume (None))))))\n\
(def not-a-handler (fn (x) (+ x 1)))";

/// The env after checking `src` (as `tests/handlers.rs` `run` does).
fn env_of(src: &str) -> Env {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .env
}

fn env() -> Env {
    env_of(STORE)
}

fn env_with(extra: &str) -> Env {
    env_of(&format!("{STORE}\n{extra}"))
}

#[test]
fn a_law_may_perform_its_effects_operations() {
    let body = parse_expr("(fn (k v) (do (put k v) (eq (get k) (Some v))))").unwrap();
    let c = check_effect_law(&env(), "Store", "put-get", &body).unwrap();
    assert!(c.effects.is_empty());
}

#[test]
fn a_law_may_not_do_anything_else() {
    for src in [
        "(fn (k) (do (println \"x\") true))",              // io
        "(fn (k) (eq (/ k 0) 1))",                         // exn
        "(fn (k) (let ((r (ref k))) (eq (ref-get r) k)))", // st
    ] {
        let e = check_effect_law(&env(), "Store", "l", &parse_expr(src).unwrap()).unwrap_err();
        assert_eq!(e[0].code, "effect.law_effects", "{src}: {e:?}");
        assert_eq!(e[0].path.as_deref(), Some("Store/l/body"));
    }
}

#[test]
fn a_law_is_a_function_to_bool() {
    for src in ["true", "(fn (k) k)"] {
        let e = check_effect_law(&env(), "Store", "l", &parse_expr(src).unwrap()).unwrap_err();
        assert_eq!(e[0].code, "effect.bad_law", "{src}: {e:?}");
        assert_eq!(e[0].path.as_deref(), Some("Store/l/body"));
    }
}

#[test]
fn a_law_may_not_perform_another_effect() {
    let env = env_with("(effect Ask (ask : (-> Int)))");
    let e = check_effect_law(
        &env,
        "Store",
        "l",
        &parse_expr("(fn () (eq (ask) 1))").unwrap(),
    )
    .unwrap_err();
    assert_eq!(e[0].code, "effect.law_effects");
    assert!(e[0].message.contains("Ask"), "{e:?}");
}

#[test]
fn conformance_applies_the_law_under_the_handler() {
    let body = parse_expr("(fn (k v) (do (put k v) (eq (get k) (Some v))))").unwrap();
    let c = elaborate_conformance(&env(), "with-memory-store", "Store", "put-get", &body).unwrap();
    assert_eq!(
        c.expr.to_sexpr().to_string(),
        "(fn (k v) (with-memory-store (fn () (do (put k v) (eq (get k) (Some v))))))"
    );
    assert!(c.checked.effects.is_empty());
}

#[test]
fn a_non_handler_is_refused() {
    let body = parse_expr("(fn (k) (eq (get k) (get k)))").unwrap();
    let e = elaborate_conformance(&env(), "not-a-handler", "Store", "l", &body).unwrap_err();
    assert_eq!(e[0].code, "conforms.not_a_handler");
    assert_eq!(e[0].path.as_deref(), Some("not-a-handler/l"));
    assert!(
        e[0].hint
            .as_deref()
            .unwrap()
            .contains("(-> (-> Unit (! [Store | e] a)) (! e a))")
    );
}

#[test]
fn a_handler_of_another_effect_is_refused() {
    let env = env_with(
        "(effect Ask (ask : (-> Int)))\n(def with-ask (fn (th) (handle (th unit) (ask (k) (k 1)))))",
    );
    let body = parse_expr("(fn (k) (eq (get k) (get k)))").unwrap();
    let e = elaborate_conformance(&env, "with-ask", "Store", "l", &body).unwrap_err();
    assert_eq!(e[0].code, "conforms.not_a_handler");
}

#[test]
fn a_law_parameter_may_not_shadow_the_handler() {
    let body = parse_expr("(fn (with-memory-store) true)").unwrap();
    let e = elaborate_conformance(&env(), "with-memory-store", "Store", "l", &body).unwrap_err();
    assert_eq!(e[0].code, "conforms.shadowed");
}

#[test]
fn a_handler_that_leaves_the_effect_unhandled_is_refused() {
    let env = env_with(
        "(def forwards (fn (th) (th unit)))\n(def puts-too (fn (th) (do (put 0 0) (with-memory-store th))))",
    );
    let body = parse_expr("(fn (k) (eq (get k) (get k)))").unwrap();
    for (h, why) in [("forwards", "thunk"), ("puts-too", "unhandled")] {
        let e = elaborate_conformance(&env, h, "Store", "l", &body).unwrap_err();
        assert_eq!(e[0].code, "conforms.not_a_handler", "{h}: {e:?}");
        assert!(e[0].message.contains(why), "{h}: {e:?}");
    }
}

#[test]
fn a_handler_may_leave_residual_effects() {
    let body = parse_expr("(fn (k v) (do (put k v) (eq (get k) (Some v))))").unwrap();
    let env = env();
    let c = elaborate_conformance(&env, "with-io-store", "Store", "put-get", &body).unwrap();
    let (labels, user) = property_effects(&env, &c.checked.scheme, c.checked.effects, None);
    assert!(labels.names().contains(&"io"), "{:?}", labels.names());
    assert!(user.is_empty(), "{user:?}");
}

#[test]
fn a_handler_must_call_its_thunk_with_unit() {
    let env = env_with(
        "(def with-one (fn (th) (handle (th 1) (put (k v r) (r unit)) (get (k r) (r (None))))))",
    );
    let body = parse_expr("(fn (k) (eq (get k) (get k)))").unwrap();
    let e = elaborate_conformance(&env, "with-one", "Store", "l", &body).unwrap_err();
    assert_eq!(e[0].code, "conforms.not_a_handler", "{e:?}");
}

/// std's Fs as images mount it, with one operation.
const STD_FS: &str = "(effect lib.std.fs.Fs (lib.std.fs.fs-read : (-> String String)))";

fn refusal_hint(src: &str) -> String {
    let e = check_program(
        &Env::new(),
        &parse_program(&format!("{STD_FS}\n{src}")).unwrap(),
    )
    .unwrap_err();
    let d = e
        .iter()
        .find(|d| d.code == "type.unhandled_effect")
        .unwrap_or_else(|| panic!("{e:?}"));
    d.hint.clone().unwrap_or_default()
}

#[test]
fn a_caf_leaving_std_fs_unhandled_is_pointed_at_with_real_fs() {
    let hint = refusal_hint("(def text (lib.std.fs.fs-read \"p\"))");
    assert!(hint.contains("with-real-fs"), "{hint}");
}

#[test]
fn a_task_thunk_leaving_std_fs_unhandled_is_pointed_at_with_real_fs() {
    let hint = refusal_hint(
        "(def go (fn () (scope (fn (s) (await (spawn (fn () (lib.std.fs.fs-read \"p\")) s))))))",
    );
    assert!(hint.contains("with-real-fs"), "{hint}");
}

#[test]
fn a_caf_leaving_another_effect_unhandled_is_not_pointed_at_with_real_fs() {
    let hint = refusal_hint("(effect Ask (ask : (-> Int)))\n(def n (ask))");
    assert!(!hint.contains("with-real-fs"), "{hint}");
}

//! S1 (spec §5): every builtin with two or more arguments, with its argument-order category and
//! type, as the reviewed inventory settled them (docs/superpowers/plans/
//! 2026-11-28-alang-arg-order-s1-inventory.md). A builtin added, removed or retyped without a row
//! here fails: decide its order first. Same-type rows (the shifts, write-file, append-file) keep
//! their type, so their order is pinned by behaviour (corpus arg_order.alang, file read-backs).

use alang_types::BUILTINS;

const ORDER: &[(&str, &str, &str)] = &[
    ("+", "exempt", "(-> Int Int (! [] Int))"),
    ("-", "exempt", "(-> Int Int (! [] Int))"),
    ("*", "exempt", "(-> Int Int (! [] Int))"),
    ("/", "exempt", "(-> Int Int (! [exn] Int))"),
    ("%", "exempt", "(-> Int Int (! [exn] Int))"),
    ("<", "exempt", "(-> Int Int (! [] Bool))"),
    ("<=", "exempt", "(-> Int Int (! [] Bool))"),
    (">", "exempt", "(-> Int Int (! [] Bool))"),
    (">=", "exempt", "(-> Int Int (! [] Bool))"),
    ("bit-and", "exempt", "(-> Int Int (! [] Int))"),
    ("bit-or", "exempt", "(-> Int Int (! [] Int))"),
    ("bit-xor", "exempt", "(-> Int Int (! [] Int))"),
    ("shift-left", "subject-last", "(-> Int Int (! [exn] Int))"),
    ("shift-right", "subject-last", "(-> Int Int (! [exn] Int))"),
    (
        "shift-right-logical",
        "subject-last",
        "(-> Int Int (! [exn] Int))",
    ),
    ("+.", "exempt", "(-> Float Float (! [] Float))"),
    ("-.", "exempt", "(-> Float Float (! [] Float))"),
    ("*.", "exempt", "(-> Float Float (! [] Float))"),
    ("/.", "exempt", "(-> Float Float (! [] Float))"),
    ("<.", "exempt", "(-> Float Float (! [] Bool))"),
    ("<=.", "exempt", "(-> Float Float (! [] Bool))"),
    (">.", "exempt", "(-> Float Float (! [] Bool))"),
    (">=.", "exempt", "(-> Float Float (! [] Bool))"),
    ("powf", "exempt", "(-> Float Float (! [] Float))"),
    ("atan2", "exempt", "(-> Float Float (! [] Float))"),
    ("eq", "exempt", "(forall (a) (-> a a (! [] Bool)))"),
    ("compare", "exempt", "(forall (a) (-> a a (! [] Int)))"),
    (
        "string-append",
        "exempt",
        "(-> String String (! [] String))",
    ),
    (
        "string-char-at",
        "subject-last",
        "(-> Int String (! [exn] Char))",
    ),
    (
        "substring",
        "subject-last",
        "(-> Int Int String (! [exn] String))",
    ),
    ("bytes-get", "subject-last", "(-> Int Bytes (! [exn] Int))"),
    (
        "bytes-slice",
        "subject-last",
        "(-> Int Int Bytes (! [exn] Bytes))",
    ),
    ("bytes-append", "exempt", "(-> Bytes Bytes (! [] Bytes))"),
    (
        "array-new",
        "no subject",
        "(forall (a) (-> Int a (! [st exn] (Array a))))",
    ),
    (
        "array-get",
        "subject-last",
        "(forall (a) (-> Int (Array a) (! [st exn] a)))",
    ),
    (
        "array-set!",
        "subject-last",
        "(forall (a) (-> Int a (Array a) (! [st exn] Unit)))",
    ),
    (
        "array-push!",
        "subject-last",
        "(forall (a) (-> a (Array a) (! [st] Unit)))",
    ),
    (
        "ref-set!",
        "subject-last",
        "(forall (a) (-> a (Ref a) (! [st] Unit)))",
    ),
    (
        "write-file",
        "subject-last",
        "(-> String String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "write-file-bytes",
        "subject-last",
        "(-> Bytes String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "append-file",
        "subject-last",
        "(-> String String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "tcp-connect",
        "no subject",
        "(-> String Int (! [io exn] (Result Conn NetError)))",
    ),
    (
        "tcp-listen",
        "no subject",
        "(-> String Int (! [io exn] (Result Listener NetError)))",
    ),
    (
        "tcp-read",
        "subject-last",
        "(-> Int Conn (! [io exn] (Result Bytes NetError)))",
    ),
    (
        "tcp-write",
        "subject-last",
        "(-> Bytes Conn (! [io exn] (Result Unit NetError)))",
    ),
    (
        "tls-connect",
        "subject-last",
        "(-> String (Option Bytes) Conn (! [io exn] (Result TlsConn TlsError)))",
    ),
    (
        "tls-read",
        "subject-last",
        "(-> Int TlsConn (! [io exn] (Result Bytes NetError)))",
    ),
    (
        "tls-write",
        "subject-last",
        "(-> Bytes TlsConn (! [io exn] (Result Unit NetError)))",
    ),
    (
        "spawn",
        "subject-last",
        "(forall (a e) (-> (-> Unit (! e a)) Scope (! [exn async | e] (Task a))))",
    ),
    (
        "timeout",
        "already compliant",
        "(forall (a e) (-> Int (-> Unit (! e a)) (! [exn async | e] (Option a))))",
    ),
    (
        "race",
        "exempt",
        "(forall (a b e) (-> (-> Unit (! e a)) (-> Unit (! e b)) (! [exn async | e] (Either a b))))",
    ),
    (
        "send",
        "subject-last",
        "(forall (a) (-> a (Chan a) (! [exn async] Unit)))",
    ),
    (
        "with-mutex",
        "subject-last",
        "(forall (a b e) (-> (-> a (! e (Pair a b))) (Mutex a) (! [exn async | e] b)))",
    ),
    // N7a: as `timeout`.
    (
        "within",
        "already compliant",
        "(forall (a e) (-> Int (-> Unit (! e a)) (! [exn async | e] (Option a))))",
    ),
];

/// The number of arguments of a builtin type: arrows before the result, under any `forall`.
fn arity(t: &str) -> usize {
    let t = alang_syntax::parse_type(t).unwrap();
    let mut t = &t;
    if let alang_syntax::Type::Forall(_, body) = t {
        t = body;
    }
    match t {
        alang_syntax::Type::Fun(args, _) => args.len(),
        _ => 0,
    }
}

#[test]
fn every_builtin_with_two_or_more_arguments_has_its_s1_row() {
    let mut problems = Vec::new();
    for (name, ty) in BUILTINS {
        if arity(ty) < 2 {
            continue;
        }
        match ORDER.iter().find(|(n, _, _)| n == name) {
            None => problems.push(format!("{name}: no row (decide its order, then add it)")),
            Some((_, _, want)) if want != ty => {
                problems.push(format!("{name}: type is {ty}, the S1 table says {want}"))
            }
            Some(_) => {}
        }
    }
    for (n, cat, _) in ORDER {
        if !BUILTINS.iter().any(|(b, _)| b == n) {
            problems.push(format!("{n}: a row for a builtin that does not exist"));
        }
        assert!(
            ["subject-last", "exempt", "already compliant", "no subject"].contains(cat),
            "{n}: {cat}"
        );
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

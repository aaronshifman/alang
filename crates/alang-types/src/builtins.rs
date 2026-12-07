//! Built-in functions: their names and types, written as alang type text.
//! Their runtime implementations come with lowering (plan 5) and the runtime (plan 6).

use std::collections::BTreeMap;

use alang_syntax::{AstPath, parse_type};

use crate::annot::{Holes, annotation};
use crate::env::Env;
use crate::ty::{Scheme, Ty};

pub const BUILTINS: &[(&str, &str)] = &[
    // Int arithmetic and comparison.
    ("+", "(-> Int Int (! [] Int))"),
    ("-", "(-> Int Int (! [] Int))"),
    ("*", "(-> Int Int (! [] Int))"),
    ("/", "(-> Int Int (! [exn] Int))"),
    ("%", "(-> Int Int (! [exn] Int))"),
    ("<", "(-> Int Int (! [] Bool))"),
    ("<=", "(-> Int Int (! [] Bool))"),
    (">", "(-> Int Int (! [] Bool))"),
    (">=", "(-> Int Int (! [] Bool))"),
    // Bitwise operations on the 63-bit two's-complement value (B1). `shift-left` wraps within
    // the 63 bits like `*`; a shift amount outside 0..=62 faults (`int.bad_shift`).
    ("bit-and", "(-> Int Int (! [] Int))"),
    ("bit-or", "(-> Int Int (! [] Int))"),
    ("bit-xor", "(-> Int Int (! [] Int))"),
    ("bit-not", "(-> Int (! [] Int))"),
    ("bit-count", "(-> Int (! [] Int))"),
    ("shift-left", "(-> Int Int (! [exn] Int))"),
    ("shift-right", "(-> Int Int (! [exn] Int))"),
    ("shift-right-logical", "(-> Int Int (! [exn] Int))"),
    // Float arithmetic and conversion.
    ("+.", "(-> Float Float (! [] Float))"),
    ("-.", "(-> Float Float (! [] Float))"),
    ("*.", "(-> Float Float (! [] Float))"),
    ("/.", "(-> Float Float (! [] Float))"),
    ("<.", "(-> Float Float (! [] Bool))"),
    ("<=.", "(-> Float Float (! [] Bool))"),
    (">.", "(-> Float Float (! [] Bool))"),
    (">=.", "(-> Float Float (! [] Bool))"),
    ("int->float", "(-> Int (! [] Float))"),
    ("float->int", "(-> Float (! [] Int))"),
    // Float math (B1): IEEE results outside the domain, like `/.`.
    ("sqrt", "(-> Float (! [] Float))"),
    ("floor", "(-> Float (! [] Float))"),
    ("ceil", "(-> Float (! [] Float))"),
    ("round", "(-> Float (! [] Float))"),
    ("trunc", "(-> Float (! [] Float))"),
    ("exp", "(-> Float (! [] Float))"),
    ("log", "(-> Float (! [] Float))"),
    ("log2", "(-> Float (! [] Float))"),
    ("log10", "(-> Float (! [] Float))"),
    ("sin", "(-> Float (! [] Float))"),
    ("cos", "(-> Float (! [] Float))"),
    ("tan", "(-> Float (! [] Float))"),
    ("asin", "(-> Float (! [] Float))"),
    ("acos", "(-> Float (! [] Float))"),
    ("atan", "(-> Float (! [] Float))"),
    ("powf", "(-> Float Float (! [] Float))"),
    ("atan2", "(-> Float Float (! [] Float))"),
    ("is-nan", "(-> Float (! [] Bool))"),
    ("is-infinite", "(-> Float (! [] Bool))"),
    ("is-finite", "(-> Float (! [] Bool))"),
    ("string->float", "(-> String (! [] (Option Float)))"),
    // Booleans.
    ("not", "(-> Bool (! [] Bool))"),
    // Structural operations (first-order types only).
    ("eq", "(forall (a) (-> a a (! [] Bool)))"),
    ("compare", "(forall (a) (-> a a (! [] Int)))"),
    ("hash", "(forall (a) (-> a (! [] Int)))"),
    ("show", "(forall (a) (-> a (! [] String)))"),
    // Strings and characters. Indices are byte offsets into the UTF-8 encoding; `string-char-at`
    // and `substring` fault on a non-boundary offset, `int->char` on a non-scalar value.
    ("string-append", "(-> String String (! [] String))"),
    ("string-length", "(-> String (! [] Int))"),
    ("string-char-at", "(-> Int String (! [exn] Char))"),
    ("substring", "(-> Int Int String (! [exn] String))"),
    ("char->int", "(-> Char (! [] Int))"),
    ("int->char", "(-> Int (! [exn] Char))"),
    ("char->string", "(-> Char (! [] String))"),
    // Bytes (B1): immutable byte strings. Indices fault out of range; `bytes-slice` is start to
    // end exclusive; bytes-from-array faults on an element outside 0..=255 (`eval.bad_byte`).
    ("bytes-length", "(-> Bytes (! [] Int))"),
    ("bytes-get", "(-> Int Bytes (! [exn] Int))"),
    ("bytes-slice", "(-> Int Int Bytes (! [exn] Bytes))"),
    ("bytes-append", "(-> Bytes Bytes (! [] Bytes))"),
    ("string->bytes", "(-> String (! [] Bytes))"),
    ("bytes->string", "(-> Bytes (! [] (Option String)))"),
    ("bytes-from-array", "(-> (Array Int) (! [st exn] Bytes))"),
    ("bytes-to-array", "(-> Bytes (! [st] (Array Int)))"),
    // Mutable arrays.
    (
        "array-new",
        "(forall (a) (-> Int a (! [st exn] (Array a))))",
    ),
    ("array-length", "(forall (a) (-> (Array a) (! [st] Int)))"),
    (
        "array-get",
        "(forall (a) (-> Int (Array a) (! [st exn] a)))",
    ),
    (
        "array-set!",
        "(forall (a) (-> Int a (Array a) (! [st exn] Unit)))",
    ),
    ("array-push!", "(forall (a) (-> a (Array a) (! [st] Unit)))"),
    // Mutable references.
    ("ref", "(forall (a) (-> a (! [st] (Ref a))))"),
    ("ref-get", "(forall (a) (-> (Ref a) (! [st] a)))"),
    ("ref-set!", "(forall (a) (-> a (Ref a) (! [st] Unit)))"),
    // IO and process control. IO is a yield point, so it can fault (`mutex.yield_while_locked`).
    // `print` writes the string as-is, no newline; `println` appends a trailing newline.
    ("print", "(-> String (! [io exn] Unit))"),
    ("println", "(-> String (! [io exn] Unit))"),
    ("eprint", "(-> String (! [io exn] Unit))"),
    ("eprintln", "(-> String (! [io exn] Unit))"),
    ("read-line", "(-> Unit (! [io exn] (Option String)))"),
    (
        "read-file",
        "(-> String (! [io exn] (Result String IoError)))",
    ),
    (
        "write-file",
        "(-> String String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "read-file-bytes",
        "(-> String (! [io exn] (Result Bytes IoError)))",
    ),
    (
        "write-file-bytes",
        "(-> Bytes String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "append-file",
        "(-> String String (! [io exn] (Result Unit IoError)))",
    ),
    (
        "list-dir",
        "(-> String (! [io exn] (Result (Array String) IoError)))",
    ),
    (
        "file-info",
        "(-> String (! [io exn] (Result FileInfo IoError)))",
    ),
    // N7a: the canonical absolute path (symlinks resolved, `.` and `..` removed); the file
    // must exist.
    (
        "real-path",
        "(-> String (! [io exn] (Result String IoError)))",
    ),
    // The program's arguments, without argv[0] (the program name); empty in eval.
    ("args", "(-> Unit (! [io] (Array String)))"),
    ("env-var", "(-> String (! [io exn] (Option String)))"),
    ("cwd", "(-> Unit (! [io exn] String))"),
    // `sleep` and `now-ms` run on the virtual clock in checks: async, not io (spec §3).
    ("sleep", "(-> Int (! [exn async] Unit))"),
    ("now-ms", "(-> Unit (! [async] Int))"),
    ("wall-ms", "(-> Unit (! [io] Int))"),
    // 63 bits of OS entropy (B1), to seed std.random; io, so properties and splices can't.
    ("random-seed", "(-> Unit (! [io] Int))"),
    // Networking (N4). Sockets close when their last reference is dropped; tcp-close and
    // listener-close close early. Hosts are names or IP literals; a port outside 0..=65535
    // faults (net.bad_port), a read size outside 1..=1048576 faults (net.bad_size).
    (
        "net-resolve",
        "(-> String (! [io exn] (Result (Array String) NetError)))",
    ),
    (
        "tcp-connect",
        "(-> String Int (! [io exn] (Result Conn NetError)))",
    ),
    (
        "tcp-listen",
        "(-> String Int (! [io exn] (Result Listener NetError)))",
    ),
    (
        "tcp-accept",
        "(-> Listener (! [io exn] (Result Conn NetError)))",
    ),
    (
        "tcp-read",
        "(-> Int Conn (! [io exn] (Result Bytes NetError)))",
    ),
    (
        "tcp-write",
        "(-> Bytes Conn (! [io exn] (Result Unit NetError)))",
    ),
    (
        "tcp-shutdown",
        "(-> Conn (! [io exn] (Result Unit NetError)))",
    ),
    ("tcp-close", "(-> Conn (! [io] Unit))"),
    ("listener-close", "(-> Listener (! [io] Unit))"),
    (
        "conn-addrs",
        "(-> Conn (! [io] (Pair (Pair String Int) (Pair String Int))))",
    ),
    ("listener-addr", "(-> Listener (! [io] (Pair String Int)))"),
    // TLS (N6). A TlsConn closes when its last reference is dropped (sending close_notify as
    // best it can); tls-close closes early. tls-connect takes its Conn. Read sizes as tcp-read.
    (
        "tls-connect",
        "(-> String (Option Bytes) Conn (! [io exn] (Result TlsConn TlsError)))",
    ),
    (
        "tls-read",
        "(-> Int TlsConn (! [io exn] (Result Bytes NetError)))",
    ),
    (
        "tls-write",
        "(-> Bytes TlsConn (! [io exn] (Result Unit NetError)))",
    ),
    ("tls-close", "(-> TlsConn (! [io] Unit))"),
    ("tls-info", "(-> TlsConn (! [io] (Pair String String)))"),
    ("exit", "(forall (a) (-> Int (! [io] a)))"),
    ("panic", "(forall (a) (-> String (! [exn] a)))"),
    // Concurrency (spec 3.3-3.4). Variables listed in SENDABLE must be sendable. A thunk's
    // effects are the caller's: `e` passes them through.
    (
        "scope",
        "(forall (a e) (-> (-> Scope (! e a)) (! [exn async | e] a)))",
    ),
    (
        "spawn",
        "(forall (a e) (-> (-> Unit (! e a)) Scope (! [exn async | e] (Task a))))",
    ),
    ("await", "(forall (a) (-> (Task a) (! [exn async] a)))"),
    ("cancel", "(forall (a) (-> (Task a) (! [exn async] Unit)))"),
    (
        "timeout",
        "(forall (a e) (-> Int (-> Unit (! e a)) (! [exn async | e] (Option a))))",
    ),
    (
        "race",
        "(forall (a b e) (-> (-> Unit (! e a)) (-> Unit (! e b)) (! [exn async | e] (Either a b))))",
    ),
    ("yield", "(-> Unit (! [exn async] Unit))"),
    ("chan", "(forall (a) (-> Int (! [exn async] (Chan a))))"),
    ("send", "(forall (a) (-> a (Chan a) (! [exn async] Unit)))"),
    (
        "recv",
        "(forall (a) (-> (Chan a) (! [exn async] (Option a))))",
    ),
    ("close", "(forall (a) (-> (Chan a) (! [exn async] Unit)))"),
    ("mutex", "(forall (a) (-> a (! [async] (Mutex a))))"),
    (
        "with-mutex",
        "(forall (a b e) (-> (-> a (! e (Pair a b))) (Mutex a) (! [exn async | e] b)))",
    ),
    // Same-task catch points (N7a). catch-fault: a fault in f is (Err (Pair code message)),
    // and exn leaves the row. It never catches the enclosing task's cancellation, a stack
    // overflow (eval.stack_overflow: natively it ends the run), deadlock, internal, the budgets
    // (eval.budget_exceeded, eval.timeout, out of memory, too many tasks), or exit. The message
    // of a fault several tasks raised ends in " (and N more fault(s) in other tasks)".
    // within: None once ms run out (f is unwound at its next yield point, and gives (Some v) if
    // it finishes first). An expiry unwinds a parked tcp-write or tls-write like a cancellation:
    // a prefix of the bytes may have been sent, and the Conn stays usable. ms <= 0 has expired
    // at once: f unwinds at its first yield point, unlike timeout 0, whose deadline is a timer
    // that a completion at that instant still beats. Among withins due at the same instant the
    // outermost wins: nested withins with equal deadlines give (None) in both backends, as the
    // next yield point unwinds to the outermost expired one. A within and a timeout inside it due
    // at the same instant differ between the backends: (within 50 (fn () (timeout 50 f))) is
    // (Some (None)) on the interpreter's virtual clock (the timeout's deadline fires first) and
    // (None) natively (the within wins). A known gap, not to rely on.
    (
        "catch-fault",
        "(forall (a e) (-> (-> Unit (! [exn | e] a)) (! e (Result a (Pair String String)))))",
    ),
    (
        "within",
        "(forall (a e) (-> Int (-> Unit (! e a)) (! [exn async | e] (Option a))))",
    ),
];

/// Heap reads: built-ins that hand back a value previously put into mutable or shared storage,
/// with the type variable of that value. A function read this way may call back into its reader
/// (Landin's knot), so a read of anything but first-order data has `div`
/// (`Checker::decide_heap_reads`). `with-mutex` hands the guarded value to its callback.
pub(crate) const HEAP_READS: &[(&str, &str)] = &[
    ("ref-get", "a"),
    ("array-get", "a"),
    ("recv", "a"),
    ("await", "a"),
    ("with-mutex", "a"),
];

/// The index, in `scheme`'s variables, of the heap-read built-in `name`'s element variable
/// (`HEAP_READS`); `None` for any other name.
pub(crate) fn heap_read_var(name: &str, scheme: &Scheme) -> Option<usize> {
    let (_, var) = HEAP_READS.iter().find(|(n, _)| *n == name)?;
    Some(
        scheme
            .vars
            .iter()
            .position(|v| v.name == *var)
            .expect("HEAP_READS names a variable of the built-in"),
    )
}

/// Built-ins whose type variables carry the first-order constraint.
pub const STRUCTURAL: &[&str] = &["eq", "compare", "hash", "show"];

/// Built-ins whose type variables must be sendable (spec 4.1), by variable name.
pub const SENDABLE: &[(&str, &[&str])] = &[
    ("spawn", &["a"]),
    ("timeout", &["a"]),
    ("race", &["a", "b"]),
    ("chan", &["a"]),
    ("send", &["a"]),
    ("recv", &["a"]),
    ("close", &["a"]),
    ("mutex", &["a"]),
    ("with-mutex", &["a"]),
];

/// Built-ins whose row variables are task rows (H9), by variable name: the thunk runs on
/// another task (C2 `start_group`), where no user handler is installed. `scope` and
/// `with-mutex` run their callbacks on the current task. A call instantiates the thunk row
/// apart from the call's row, linked to it (H23, `Checker::lookup`).
pub const TASK_ROWS: &[(&str, &[&str])] =
    &[("spawn", &["e"]), ("timeout", &["e"]), ("race", &["e"])];

/// `t` with `RowGen(j)` replaced by `RowGen(k)` in the rows of its result spine, but not in its
/// arguments: a `TASK_ROWS` built-in's thunk row apart from its call's row (H23).
pub(crate) fn split_spine(t: &Ty, j: u32, k: u32) -> Ty {
    match t {
        Ty::Fun(a, e, r) => {
            let e = match &**e {
                Ty::Row(l, u, Some(tail)) if **tail == Ty::RowGen(j) => {
                    Ty::Row(*l, u.clone(), Some(Box::new(Ty::RowGen(k))))
                }
                Ty::RowGen(i) if *i == j => Ty::RowGen(k),
                other => other.clone(),
            };
            Ty::arrow((**a).clone(), e, split_spine(r, j, k))
        }
        other => other.clone(),
    }
}

/// Parses the table. `env` must already contain the built-in types. Panics on a malformed entry:
/// the table is a compile-time constant, and the tests check every entry.
pub fn builtin_schemes(env: &Env) -> BTreeMap<String, Scheme> {
    BUILTINS
        .iter()
        .map(|(name, src)| {
            let t = parse_type(src)
                .unwrap_or_else(|e| panic!("builtin `{name}` has a malformed type: {e:?}"));
            let a = annotation(env, &t, &AstPath::root(*name), Holes::Quantify)
                .unwrap_or_else(|e| panic!("builtin `{name}` has an invalid type: {e:?}"));
            let mut s = a.scheme;
            if STRUCTURAL.contains(name) {
                for v in &mut s.vars {
                    v.first_order = true;
                }
            }
            if let Some((_, names)) = SENDABLE.iter().find(|(n, _)| n == name) {
                for n in *names {
                    let v =
                        s.vars.iter_mut().find(|v| v.name == *n).unwrap_or_else(|| {
                            panic!("SENDABLE names a missing variable of `{name}`")
                        });
                    v.sendable = true;
                }
            }
            if let Some((_, names)) = TASK_ROWS.iter().find(|(n, _)| n == name) {
                for n in *names {
                    let j = a
                        .rows
                        .iter()
                        .position(|r| r.as_deref() == Some(*n))
                        .unwrap_or_else(|| panic!("TASK_ROWS names a missing row of `{name}`"))
                        as u32;
                    s.task_rows.push(j);
                }
                s.task_rows.sort();
            }
            (name.to_string(), s)
        })
        .collect()
}

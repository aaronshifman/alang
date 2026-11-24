//! Built-in functions: their names and types, written as alang type text.
//! Their runtime implementations come with lowering (plan 5) and the runtime (plan 6).

use std::collections::BTreeMap;

use alang_syntax::{AstPath, parse_type};

use crate::annot::annotation_scheme;
use crate::env::Env;
use crate::ty::Scheme;

pub const BUILTINS: &[(&str, &str)] = &[
    // Int arithmetic and comparison.
    ("+", "(-> Int Int Int)"),
    ("-", "(-> Int Int Int)"),
    ("*", "(-> Int Int Int)"),
    ("/", "(-> Int Int Int)"),
    ("%", "(-> Int Int Int)"),
    ("<", "(-> Int Int Bool)"),
    ("<=", "(-> Int Int Bool)"),
    (">", "(-> Int Int Bool)"),
    (">=", "(-> Int Int Bool)"),
    // Float arithmetic and conversion.
    ("+.", "(-> Float Float Float)"),
    ("-.", "(-> Float Float Float)"),
    ("*.", "(-> Float Float Float)"),
    ("/.", "(-> Float Float Float)"),
    ("<.", "(-> Float Float Bool)"),
    ("<=.", "(-> Float Float Bool)"),
    (">.", "(-> Float Float Bool)"),
    (">=.", "(-> Float Float Bool)"),
    ("int->float", "(-> Int Float)"),
    ("float->int", "(-> Float Int)"),
    // Booleans.
    ("not", "(-> Bool Bool)"),
    // Structural operations (first-order types only).
    ("eq", "(forall (a) (-> a a Bool))"),
    ("compare", "(forall (a) (-> a a Int))"),
    ("hash", "(forall (a) (-> a Int))"),
    ("show", "(forall (a) (-> a String))"),
    // Strings and characters. Indices are byte offsets into the UTF-8 encoding; `string-char-at`
    // and `substring` fault on a non-boundary offset.
    ("string-append", "(-> String String String)"),
    ("string-length", "(-> String Int)"),
    ("string-char-at", "(-> String Int Char)"),
    ("substring", "(-> String Int Int String)"),
    ("char->int", "(-> Char Int)"),
    ("int->char", "(-> Int Char)"),
    ("char->string", "(-> Char String)"),
    // Mutable arrays.
    ("array-new", "(forall (a) (-> Int a (Array a)))"),
    ("array-length", "(forall (a) (-> (Array a) Int))"),
    ("array-get", "(forall (a) (-> (Array a) Int a))"),
    ("array-set!", "(forall (a) (-> (Array a) Int a Unit))"),
    ("array-push!", "(forall (a) (-> (Array a) a Unit))"),
    // Mutable references.
    ("ref", "(forall (a) (-> a (Ref a)))"),
    ("ref-get", "(forall (a) (-> (Ref a) a))"),
    ("ref-set!", "(forall (a) (-> (Ref a) a Unit))"),
    // IO and process control.
    // `print` writes the string as-is, no newline; `println` appends a trailing newline.
    ("print", "(-> String Unit)"),
    ("println", "(-> String Unit)"),
    ("eprint", "(-> String Unit)"),
    ("eprintln", "(-> String Unit)"),
    ("read-line", "(-> Unit (Option String))"),
    ("read-file", "(-> String (Result String IoError))"),
    ("write-file", "(-> String String (Result Unit IoError))"),
    ("append-file", "(-> String String (Result Unit IoError))"),
    ("list-dir", "(-> String (Result (Array String) IoError))"),
    ("file-info", "(-> String (Result FileInfo IoError))"),
    ("args", "(-> Unit (Array String))"),
    ("env-var", "(-> String (Option String))"),
    ("cwd", "(-> Unit String)"),
    ("sleep", "(-> Int Unit)"),
    ("now-ms", "(-> Unit Int)"),
    ("wall-ms", "(-> Unit Int)"),
    ("exit", "(forall (a) (-> Int a))"),
    ("panic", "(forall (a) (-> String a))"),
    // Concurrency (spec 3.3-3.4). Variables listed in SENDABLE must be sendable.
    ("scope", "(forall (a) (-> (-> Scope a) a))"),
    ("spawn", "(forall (a) (-> Scope (-> Unit a) (Task a)))"),
    ("await", "(forall (a) (-> (Task a) a))"),
    ("cancel", "(forall (a) (-> (Task a) Unit))"),
    ("timeout", "(forall (a) (-> Int (-> Unit a) (Option a)))"),
    (
        "race",
        "(forall (a b) (-> (-> Unit a) (-> Unit b) (Either a b)))",
    ),
    ("yield", "(-> Unit Unit)"),
    ("chan", "(forall (a) (-> Int (Chan a)))"),
    ("send", "(forall (a) (-> (Chan a) a Unit))"),
    ("recv", "(forall (a) (-> (Chan a) (Option a)))"),
    ("close", "(forall (a) (-> (Chan a) Unit))"),
    ("mutex", "(forall (a) (-> a (Mutex a)))"),
    (
        "with-mutex",
        "(forall (a b) (-> (Mutex a) (-> a (Pair a b)) b))",
    ),
];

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

/// Parses the table. `env` must already contain the built-in types. Panics on a malformed entry:
/// the table is a compile-time constant, and the tests check every entry.
pub fn builtin_schemes(env: &Env) -> BTreeMap<String, Scheme> {
    BUILTINS
        .iter()
        .map(|(name, src)| {
            let t = parse_type(src)
                .unwrap_or_else(|e| panic!("builtin `{name}` has a malformed type: {e:?}"));
            let mut s = annotation_scheme(env, &t, &AstPath::root(*name))
                .unwrap_or_else(|e| panic!("builtin `{name}` has an invalid type: {e:?}"));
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
            (name.to_string(), s)
        })
        .collect()
}

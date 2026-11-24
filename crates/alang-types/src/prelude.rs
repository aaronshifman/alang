//! The prelude: data types every program can use and the runtime can build (spec §3.1).

use alang_syntax::{DataDecl, TopLevel, parse_program};

use crate::data::check_data_batch;
use crate::env::Env;

/// Each prelude type's name and canonical declaration, in declaration order. User code may not
/// redefine these types or reuse their constructors' names. Type parameters are named `a`, `b`,
/// as the store names them when it rebuilds an environment.
pub const PRELUDE: &[(&str, &str)] = &[
    ("Option", "(data (Option a) (None) (Some a))"),
    ("Either", "(data (Either a b) (Left a) (Right b))"),
    ("Pair", "(data (Pair a b) (Pair a b))"),
    ("Result", "(data (Result a b) (Ok a) (Err b))"),
    (
        "IoError",
        "(data IoError (NotFound) (PermissionDenied) (AlreadyExists) (IsDirectory) (Other String))",
    ),
    // FileInfo fields: size in bytes, is-dir, mtime in ms since the epoch.
    ("FileInfo", "(data FileInfo (FileInfo Int Bool Int))"),
];

/// Adds the prelude's types to `env`. Panics if the table is malformed: it is a constant, and
/// the tests check it.
pub(crate) fn add_prelude(env: &mut Env) {
    let decls: Vec<DataDecl> = PRELUDE
        .iter()
        .map(|(name, src)| match parse_program(src).as_deref() {
            Ok([TopLevel::Data(d)]) => d.clone(),
            r => panic!("prelude type `{name}` is not one data declaration: {r:?}"),
        })
        .collect();
    let errs = check_data_batch(env, &decls);
    assert!(errs.is_empty(), "the prelude has errors: {errs:?}");
}

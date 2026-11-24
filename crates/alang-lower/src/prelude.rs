//! The prelude constructors that primitives build (spec §3.1). `Program::prelude[c as usize]`
//! is constructor `c`'s id; `runtime.c` indexes `alang_prelude_ctors` with the same order.

/// In this order; `runtime.c`'s `P_*` enum must match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreludeCtor {
    None,
    Some,
    Left,
    Right,
    Pair,
    Ok,
    Err,
    NotFound,
    PermissionDenied,
    AlreadyExists,
    IsDirectory,
    Other,
    FileInfo,
}

/// Constructor names, indexed by `PreludeCtor as usize`.
pub const PRELUDE_CTORS: [&str; 13] = [
    "None",
    "Some",
    "Left",
    "Right",
    "Pair",
    "Ok",
    "Err",
    "NotFound",
    "PermissionDenied",
    "AlreadyExists",
    "IsDirectory",
    "Other",
    "FileInfo",
];

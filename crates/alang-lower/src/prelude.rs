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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn variants_match_the_name_table() {
        use PreludeCtor::*;
        let all = [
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
        ];
        assert_eq!(FileInfo as usize + 1, PRELUDE_CTORS.len());
        assert_eq!(all.len(), PRELUDE_CTORS.len());
        for v in all {
            assert_eq!(format!("{v:?}"), PRELUDE_CTORS[v as usize]);
        }
    }
}

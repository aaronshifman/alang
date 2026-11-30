//! The prelude constructors that primitives build (spec §3.1). `Program::prelude[c as usize]`
//! is constructor `c`'s id, over the three prelude groups (main, then net: N4 plan A4, then tls: N6
//! plan A8); `runtime.c`
//! indexes `alang_prelude_ctors` with the same order.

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
    Refused,
    Reset,
    Unreachable,
    HostNotFound,
    AddrInUse,
    NotAllowed,
    Closed,
    Busy,
    NetOther,
    TlsNet,
    BadCert,
    NameMismatch,
    Expired,
    UntrustedRoot,
    Handshake,
}

/// Constructor names, indexed by `PreludeCtor as usize`.
pub const PRELUDE_CTORS: [&str; 28] = [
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
    "Refused",
    "Reset",
    "Unreachable",
    "HostNotFound",
    "AddrInUse",
    "NotAllowed",
    "Closed",
    "Busy",
    "NetOther",
    "TlsNet",
    "BadCert",
    "NameMismatch",
    "Expired",
    "UntrustedRoot",
    "Handshake",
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
            Refused,
            Reset,
            Unreachable,
            HostNotFound,
            AddrInUse,
            NotAllowed,
            Closed,
            Busy,
            NetOther,
            TlsNet,
            BadCert,
            NameMismatch,
            Expired,
            UntrustedRoot,
            Handshake,
        ];
        assert_eq!(Handshake as usize + 1, PRELUDE_CTORS.len());
        assert_eq!(all.len(), PRELUDE_CTORS.len());
        for v in all {
            assert_eq!(format!("{v:?}"), PRELUDE_CTORS[v as usize]);
        }
    }
}

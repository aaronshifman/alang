//! The builtins as primitive operations.

use alang_store::{HTy, TyRef};

use crate::ir::{Elem, Prim};

/// Every builtin: its name, its primitive, and how many arguments it takes.
pub const PRIMS: &[(&str, Prim, usize)] = &[
    ("+", Prim::Add, 2),
    ("-", Prim::Sub, 2),
    ("*", Prim::Mul, 2),
    ("/", Prim::Div, 2),
    ("%", Prim::Rem, 2),
    ("<", Prim::Lt, 2),
    ("<=", Prim::Le, 2),
    (">", Prim::Gt, 2),
    (">=", Prim::Ge, 2),
    ("bit-and", Prim::BitAnd, 2),
    ("bit-or", Prim::BitOr, 2),
    ("bit-xor", Prim::BitXor, 2),
    ("bit-not", Prim::BitNot, 1),
    ("bit-count", Prim::BitCount, 1),
    ("shift-left", Prim::ShiftLeft, 2),
    ("shift-right", Prim::ShiftRight, 2),
    ("shift-right-logical", Prim::ShiftRightLogical, 2),
    ("+.", Prim::FAdd, 2),
    ("-.", Prim::FSub, 2),
    ("*.", Prim::FMul, 2),
    ("/.", Prim::FDiv, 2),
    ("<.", Prim::FLt, 2),
    ("<=.", Prim::FLe, 2),
    (">.", Prim::FGt, 2),
    (">=.", Prim::FGe, 2),
    ("int->float", Prim::IntToFloat, 1),
    ("float->int", Prim::FloatToInt, 1),
    ("sqrt", Prim::Sqrt, 1),
    ("floor", Prim::Floor, 1),
    ("ceil", Prim::Ceil, 1),
    ("round", Prim::Round, 1),
    ("trunc", Prim::Trunc, 1),
    ("exp", Prim::Exp, 1),
    ("log", Prim::Log, 1),
    ("log2", Prim::Log2, 1),
    ("log10", Prim::Log10, 1),
    ("sin", Prim::Sin, 1),
    ("cos", Prim::Cos, 1),
    ("tan", Prim::Tan, 1),
    ("asin", Prim::Asin, 1),
    ("acos", Prim::Acos, 1),
    ("atan", Prim::Atan, 1),
    ("powf", Prim::Powf, 2),
    ("atan2", Prim::Atan2, 2),
    ("is-nan", Prim::IsNan, 1),
    ("is-infinite", Prim::IsInfinite, 1),
    ("is-finite", Prim::IsFinite, 1),
    ("string->float", Prim::StringToFloat, 1),
    ("not", Prim::Not, 1),
    ("eq", Prim::Eq, 2),
    ("compare", Prim::Compare, 2),
    ("hash", Prim::Hash, 1),
    ("show", Prim::Show, 1),
    ("string-append", Prim::StringAppend, 2),
    ("string-length", Prim::StringLength, 1),
    ("string-char-at", Prim::StringCharAt, 2),
    ("substring", Prim::Substring, 3),
    ("char->int", Prim::CharToInt, 1),
    ("int->char", Prim::IntToChar, 1),
    ("char->string", Prim::CharToString, 1),
    ("bytes-length", Prim::BytesLength, 1),
    ("bytes-get", Prim::BytesGet, 2),
    ("bytes-slice", Prim::BytesSlice, 3),
    ("bytes-append", Prim::BytesAppend, 2),
    ("string->bytes", Prim::StringToBytes, 1),
    ("bytes->string", Prim::BytesToString, 1),
    ("bytes-from-array", Prim::BytesFromArray, 1),
    ("bytes-to-array", Prim::BytesToArray, 1),
    ("array-new", Prim::ArrayNew, 2),
    ("array-length", Prim::ArrayLength, 1),
    ("array-get", Prim::ArrayGet, 2),
    ("array-set!", Prim::ArraySet, 3),
    ("array-push!", Prim::ArrayPush, 2),
    ("ref", Prim::RefNew, 1),
    ("ref-get", Prim::RefGet, 1),
    ("ref-set!", Prim::RefSet, 2),
    ("print", Prim::Print, 1),
    ("println", Prim::Println, 1),
    ("eprint", Prim::Eprint, 1),
    ("eprintln", Prim::Eprintln, 1),
    ("read-line", Prim::ReadLine, 1),
    ("read-file", Prim::ReadFile, 1),
    ("write-file", Prim::WriteFile, 2),
    ("read-file-bytes", Prim::ReadFileBytes, 1),
    ("write-file-bytes", Prim::WriteFileBytes, 2),
    ("append-file", Prim::AppendFile, 2),
    ("list-dir", Prim::ListDir, 1),
    ("file-info", Prim::FileInfo, 1),
    ("real-path", Prim::RealPath, 1),
    ("args", Prim::Args, 1),
    ("env-var", Prim::EnvVar, 1),
    ("cwd", Prim::Cwd, 1),
    ("sleep", Prim::Sleep, 1),
    ("now-ms", Prim::NowMs, 1),
    ("wall-ms", Prim::WallMs, 1),
    ("random-seed", Prim::RandomSeed, 1),
    ("net-resolve", Prim::NetResolve, 1),
    ("tcp-connect", Prim::TcpConnect, 2),
    ("tcp-listen", Prim::TcpListen, 2),
    ("tcp-accept", Prim::TcpAccept, 1),
    ("tcp-read", Prim::TcpRead, 2),
    ("tcp-write", Prim::TcpWrite, 2),
    ("tcp-shutdown", Prim::TcpShutdown, 1),
    ("tcp-close", Prim::TcpClose, 1),
    ("listener-close", Prim::ListenerClose, 1),
    ("conn-addrs", Prim::ConnAddrs, 1),
    ("listener-addr", Prim::ListenerAddr, 1),
    ("tls-connect", Prim::TlsConnect, 3),
    ("tls-read", Prim::TlsRead, 2),
    ("tls-write", Prim::TlsWrite, 2),
    ("tls-close", Prim::TlsClose, 1),
    ("tls-info", Prim::TlsInfo, 1),
    ("exit", Prim::Exit, 1),
    ("panic", Prim::Panic, 1),
    ("scope", Prim::Scope, 1),
    ("spawn", Prim::Spawn, 2),
    ("await", Prim::Await, 1),
    ("cancel", Prim::Cancel, 1),
    ("timeout", Prim::Timeout, 2),
    ("race", Prim::Race, 2),
    ("yield", Prim::Yield, 1),
    ("chan", Prim::Chan, 1),
    ("send", Prim::Send, 2),
    ("recv", Prim::Recv, 1),
    ("close", Prim::Close, 1),
    ("mutex", Prim::Mutex, 1),
    ("with-mutex", Prim::WithMutex, 2),
    ("catch-fault", Prim::CatchFault, 1),
    ("within", Prim::Within, 2),
];

/// The primitives with no surface name, listed as `PRIMS` lists them: only lowering emits them,
/// and `Prim::of` never finds one. Their names are only for messages.
pub const INTERNAL_PRIMS: &[(&str, Prim, usize)] = &[
    // A typed hole reached at run time (TH1); its argument is the hole's label.
    ("<hole>", Prim::Hole, 1),
];

impl Elem {
    /// The class of element type `t` (P4 spec §4.1). `env[i]` is the class of the enclosing
    /// definition's scheme variable `Gen(i)` in a specialised clone (empty: generic code).
    /// A body's `Gen(0..n)` are its definition's scheme variables in scheme order; generalised
    /// local `let`/`letrec` parameters have indices `n..` (alang-types `finalize.rs`), which
    /// `env` never covers, so they stay `Any`.
    ///
    /// Existential (pattern) skolems never reach a stored body today: `finalize.rs` leaves them
    /// as `Ty::Skolem` and alang-store's convert refuses that (`Unfinalized`). Whoever lifts that
    /// restriction must map them to `Gen` indices at or above the scheme-variable count (read
    /// here as `Any`), never to `Unit` or a scheme index: an existential `(Array Bool)` or
    /// `(Array Char)` classed `Imm` would be misread.
    pub fn class(t: &HTy, env: &[Elem]) -> Elem {
        match t {
            HTy::Con(TyRef::Builtin(n), args) if args.is_empty() => match n.as_str() {
                "Bool" => Elem::Bool,
                "Char" => Elem::Char,
                // `Unit` may come from the type finalizer defaulting an unconstrained,
                // non-generalised variable to Unit (alang-types finalize.rs, `map_ty`). `Imm` is
                // still sound: no Bool can reach such an array without fixing the variable.
                // Existential skolems must never be defaulted like that.
                "Int" | "Unit" => Elem::Imm,
                _ => Elem::Word,
            },
            HTy::Con(..) | HTy::Fun(..) => Elem::Word,
            HTy::Gen(i) => env.get(*i as usize).copied().unwrap_or(Elem::Any),
            _ => Elem::Any,
        }
    }

    /// The `Elem` of a direct call of `prim` instantiated at `inst` (P3), under `env` (see
    /// `class`). `array-get` and `array-set!` quantify one variable, the element type, so it
    /// is `inst[0]`.
    pub fn of(prim: Prim, inst: &[HTy], env: &[Elem]) -> Elem {
        if !matches!(prim, Prim::ArrayGet | Prim::ArraySet) {
            return Elem::Any;
        }
        inst.first().map_or(Elem::Any, |t| Elem::class(t, env))
    }
}

impl Prim {
    pub fn of(name: &str) -> Option<Prim> {
        PRIMS.iter().find(|p| p.0 == name).map(|p| p.1)
    }

    pub fn arity(self) -> usize {
        self.entry().2
    }

    pub fn name(self) -> &'static str {
        self.entry().0
    }

    /// The primitive's row in `PRIMS` or `INTERNAL_PRIMS`.
    fn entry(self) -> &'static (&'static str, Prim, usize) {
        PRIMS
            .iter()
            .chain(INTERNAL_PRIMS)
            .find(|p| p.1 == self)
            .expect("every primitive is in PRIMS or INTERNAL_PRIMS")
    }

    /// Whether the primitive is a yield point (spec 4.4): the scheduler may switch tasks there,
    /// a cancelled task unwinds there, and a task holding a mutex may not reach it.
    pub fn yields(self) -> bool {
        use Prim::*;
        matches!(
            self,
            Print
                | Println
                | Eprint
                | Eprintln
                | ReadLine
                | ReadFile
                | WriteFile
                | ReadFileBytes
                | WriteFileBytes
                | AppendFile
                | ListDir
                | FileInfo
                | RealPath
                | Args
                | EnvVar
                | Cwd
                | Sleep
                | NowMs
                | WallMs
                | Yield
                | Await
                | Send
                | Recv
                | Scope
                | Timeout
                | Race
                | WithMutex
                | Within
                | NetResolve
                | TcpConnect
                | TcpListen
                | TcpAccept
                | TcpRead
                | TcpWrite
                | TcpShutdown
                | TlsConnect
                | TlsRead
                | TlsWrite
        )
    }

    /// Whether the primitive's row has `io` (V3 spec §3): it touches the world outside the run.
    /// A splice may not reach one (`splice.io`, C5 plan A6), and neither may `debug_eval`.
    pub fn is_io(self) -> bool {
        use Prim::*;
        matches!(
            self,
            Print
                | Println
                | Eprint
                | Eprintln
                | ReadLine
                | ReadFile
                | WriteFile
                | ReadFileBytes
                | WriteFileBytes
                | AppendFile
                | ListDir
                | FileInfo
                | RealPath
                | Args
                | EnvVar
                | Cwd
                | WallMs
                | RandomSeed
                | Exit
                | NetResolve
                | TcpConnect
                | TcpListen
                | TcpAccept
                | TcpRead
                | TcpWrite
                | TcpShutdown
                | TcpClose
                | ListenerClose
                | ConnAddrs
                | ListenerAddr
                | TlsConnect
                | TlsRead
                | TlsWrite
                | TlsClose
                | TlsInfo
        )
    }

    /// Whether the primitive's row has `async` (V3 spec §3): tasks, channels, mutexes and the
    /// virtual clock.
    pub fn is_async(self) -> bool {
        use Prim::*;
        matches!(
            self,
            Scope
                | Spawn
                | Await
                | Cancel
                | Timeout
                | Race
                | Yield
                | Chan
                | Send
                | Recv
                | Close
                | Mutex
                | WithMutex
                | Within
                | Sleep
                | NowMs
        )
    }

    /// Whether a call to the primitive can unwind natively: it is a yield point (cancellation
    /// is delivered there) or it can raise a task-local fault (C4 plan, B2). The rest only
    /// raise run-ending faults (out of memory, internal), so native code calls them without a
    /// landing pad. `eq`, `compare`, `hash` and `show` are not among them: they call
    /// canonical-via functions, which may fault (L1 A5).
    pub fn may_unwind(self) -> bool {
        use Prim::*;
        self.yields()
            || !matches!(
                self,
                Add | Sub
                    | Mul
                    | Lt
                    | Le
                    | Gt
                    | Ge
                    | BitAnd
                    | BitOr
                    | BitXor
                    | BitNot
                    | BitCount
                    | FAdd
                    | FSub
                    | FMul
                    | FDiv
                    | FLt
                    | FLe
                    | FGt
                    | FGe
                    | IntToFloat
                    | FloatToInt
                    | Sqrt
                    | Floor
                    | Ceil
                    | Round
                    | Trunc
                    | Exp
                    | Log
                    | Log2
                    | Log10
                    | Sin
                    | Cos
                    | Tan
                    | Asin
                    | Acos
                    | Atan
                    | Powf
                    | Atan2
                    | IsNan
                    | IsInfinite
                    | IsFinite
                    | StringToFloat
                    | Not
                    | StringAppend
                    | StringLength
                    | CharToInt
                    | CharToString
                    | BytesLength
                    | BytesAppend
                    | StringToBytes
                    | BytesToString
                    | BytesToArray
                    | ArrayLength
                    | RefNew
                    | RefGet
                    | RefSet
                    | Exit
                    | Cancel
                    | RandomSeed
                    | TcpClose
                    | ListenerClose
                    | ConnAddrs
                    | ListenerAddr
                    | TlsClose
                    | TlsInfo
            )
    }

    /// Whether the result is always an Int, Bool, Char or Unit word: exactly the builtins whose
    /// result type is one of those (P1's `scalars`; a test pins it to `alang_types::BUILTINS`).
    pub fn scalar_result(self) -> bool {
        use Prim::*;
        matches!(
            self,
            Add | Sub
                | Mul
                | Div
                | Rem
                | Lt
                | Le
                | Gt
                | Ge
                | BitAnd
                | BitOr
                | BitXor
                | BitNot
                | BitCount
                | ShiftLeft
                | ShiftRight
                | ShiftRightLogical
                | FLt
                | FLe
                | FGt
                | FGe
                | FloatToInt
                | IsNan
                | IsInfinite
                | IsFinite
                | Not
                | Eq
                | Compare
                | Hash
                | StringLength
                | StringCharAt
                | CharToInt
                | IntToChar
                | BytesLength
                | BytesGet
                | ArrayLength
                | ArraySet
                | ArrayPush
                | RefSet
                | Print
                | Println
                | Eprint
                | Eprintln
                | Sleep
                | NowMs
                | WallMs
                | RandomSeed
                | TcpClose
                | ListenerClose
                | TlsClose
                | Cancel
                | Yield
                | Send
                | Close
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::{Type, parse_type};

    /// Every builtin the checker knows is a primitive whose arity is its number of parameters.
    #[test]
    fn every_builtin_is_a_primitive() {
        for (name, ty) in alang_types::BUILTINS {
            let p = Prim::of(name).unwrap_or_else(|| panic!("builtin `{name}` has no primitive"));
            let mut t = parse_type(ty).unwrap();
            while let Type::Forall(_, b) = t {
                t = *b;
            }
            let params = match t {
                Type::Fun(ps, _) => ps.len(),
                _ => 0,
            };
            assert_eq!(p.arity(), params, "arity of `{name}`");
        }
        assert_eq!(PRIMS.len(), alang_types::BUILTINS.len());
    }

    /// The labels written in a built-in's type: every `(! [...] ...)` row's labels.
    fn labels(ty: &str) -> Vec<&str> {
        ty.split("(! [")
            .skip(1)
            .flat_map(|r| r.split([']', '|']).next().unwrap_or("").split_whitespace())
            .collect()
    }

    /// The runtime's effect predicates are exactly the builtins whose V3 row has `io` or `async`
    /// (C5 plan, A5), so a future builtin can't drift.
    #[test]
    fn is_io_and_is_async_are_the_builtin_rows() {
        for (name, prim, _) in PRIMS {
            let ty = alang_types::BUILTINS
                .iter()
                .find(|(n, _)| n == name)
                .unwrap_or_else(|| panic!("`{name}` has no type"))
                .1;
            let ls = labels(ty);
            assert_eq!(prim.is_io(), ls.contains(&"io"), "io: `{name}`: {ty}");
            assert_eq!(
                prim.is_async(),
                ls.contains(&"async"),
                "async: `{name}`: {ty}"
            );
        }
    }

    /// `scalar_result` is exactly the builtins whose result type is Int, Bool, Char or Unit.
    #[test]
    fn scalar_result_is_the_builtin_result_types() {
        for (name, prim, _) in PRIMS {
            let ty = alang_types::BUILTINS
                .iter()
                .find(|(n, _)| n == name)
                .unwrap_or_else(|| panic!("`{name}` has no type"))
                .1;
            let mut t = parse_type(ty).unwrap();
            while let Type::Forall(_, b) = t {
                t = *b;
            }
            let res = match t {
                Type::Fun(_, r) => *r,
                t => t,
            };
            let res = match res {
                Type::Eff(_, r) => *r,
                r => r,
            };
            let scalar = matches!(&res, Type::Con(n, a)
                if a.is_empty() && ["Int", "Bool", "Char", "Unit"].contains(&n.as_str()));
            assert_eq!(prim.scalar_result(), scalar, "`{name}`: {ty}");
        }
    }
}

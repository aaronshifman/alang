//! Low IR: first-order functions over values, in ANF, as a control-flow graph whose blocks take
//! parameters (join points; they become phis in LLVM).
//!
//! # The ownership contract
//!
//! Plan 6's `runtime.c` and LLVM emitter must follow this contract exactly.
//!
//! - Every variable holds **one reference** when it is defined:
//!   - `Let` results;
//!   - function parameters;
//!   - block parameters.
//! - **Consuming uses** take that reference over:
//!   - every field of `Alloc`;
//!   - every argument of `Call`;
//!   - both `clo` and `arg` of `CallClosure` (the callee receives them as its parameters 0 and 1);
//!   - every captured variable of `MakeClosure`;
//!   - `Ret x`;
//!   - every argument of `TailCall`, and `clo` and `arg` of `TailCallClosure`;
//!   - every argument of `Jump`;
//!   - `Handle`'s `body`, `clauses` and `ret` (V7);
//!   - every argument of `Perform` (V7).
//! - **Borrowing uses** leave the reference with the variable:
//!   - `Field`'s `obj`;
//!   - every argument of `Prim`;
//!   - the scrutinee of a switch;
//!   - every argument of `Code` (interpreter-only).
//! - **No op both borrows and consumes the same variable.**
//! - **Results are always owned:**
//!   - `Call`, `CallClosure`, `Alloc` and `MakeClosure` return a fresh reference.
//!   - `Handle` returns the handle's value and `Perform` the value the resumption is given,
//!     both owned.
//!   - `Field` returns a new reference: the runtime increments the field.
//!   - `Global` returns a new reference, and the global keeps its own.
//!   - `Const` of `Str`/`Float` allocates a fresh object.
//!   - A primitive returns either a fresh object or an incremented existing one. That covers
//!     `array-get`, `ref-get`, `args` and `read-file`, which return values they read from
//!     elsewhere.
//! - **Primitives that store a borrowed value increment it,** because the store takes a reference:
//!   - `array-new` stores its element `n` times;
//!   - `array-set!`, `array-push!`, `ref` and `ref-set!` each store their value.
//!
//!   `array-set!` and `ref-set!` decrement the value they replace.
//! - **Reference count.** It is a `u32`. `inc` saturates at `u32::MAX`, which makes the object
//!   immortal: once saturated, `dec` never lowers it, so the object is never freed.
//! - **`inc x` / `dec x`.** They act only on pointers; they are no-ops on immediates. `dec` to
//!   zero frees the object, then decrements its children: ctor fields, array elements, Ref
//!   contents, closure captures. Freeing is iterative, never recursive.
//! - **CAFs:**
//!   - When an initializer returns `v`, the global keeps `v`'s reference and the caller's
//!     variable gets `inc v`.
//!   - Globals are released, by a `dec`, when the program ends normally, in any order.
//! - **After a normal return** of a value `w` from the entry, and after `dec w` and releasing the
//!   globals, the heap is empty, unless the program created a cycle through a `Ref` or `Array`,
//!   which is a documented v1 leak.
//! - **No leak check after `exit` or a fault.** Frames are abandoned, so nothing is checked.
//! - **A frame paused inside a `Perform`** owns exactly what `owned_at` says, as a frame paused
//!   inside a `Call` does: the arguments are consumed and the result is undefined.

use std::collections::BTreeMap;

use alang_store::Hash;
pub use alang_store::{Binder, NO_NODE, NodeId};

pub type Var = u32;
pub type BlockId = u32;
pub type FunId = u32;
pub type GlobalId = u32;
pub type CtorId = u32;
pub type EffectId = u32;

/// A user effect the program performs or handles (V7).
#[derive(Debug, Clone, PartialEq)]
pub struct EffectInfo {
    pub hash: Hash,
    /// The effect's current name, or `Name#hash` (for messages).
    pub name: String,
    /// Each operation's name (relative, as `HOp.name`) and argument count n, in operation order.
    pub ops: Vec<(String, u32)>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Const {
    Int(i64),
    Char(char),
    Bool(bool),
    Unit,
    /// A nullary constructor (an immediate).
    Ctor(CtorId),
    Str(String),
    Float(f64),
    Bytes(Vec<u8>),
}

/// What lowering knows statically about the element type of a direct `array-get` /
/// `array-set!` site's array (P3); `Any` on every other prim and on curried wrappers. The run-time
/// layout follows from it (runtime.c packs exactly the arrays `array-new` makes from a Bool, as
/// bits, or from a Char, as 32-bit code points (P4); every other array is words): `Bool` is
/// always bit-packed, `Char` always 32-bit packed, `Imm` and `Word` never packed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Elem {
    /// Unknown (a type parameter), or not an array site: check the layout flag at run time.
    #[default]
    Any,
    /// `(Array Bool)`: packed.
    Bool,
    /// `(Array Char)`: packed, one 32-bit code point per element (P4).
    Char,
    /// `(Array Int)` or `(Array Unit)`: words, every element a scalar.
    Imm,
    /// Any other concrete element type: words, elements may be references.
    Word,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    BitCount,
    ShiftLeft,
    ShiftRight,
    ShiftRightLogical,
    FAdd,
    FSub,
    FMul,
    FDiv,
    FLt,
    FLe,
    FGt,
    FGe,
    IntToFloat,
    FloatToInt,
    Sqrt,
    Floor,
    Ceil,
    Round,
    Trunc,
    Exp,
    Log,
    Log2,
    Log10,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Powf,
    Atan2,
    IsNan,
    IsInfinite,
    IsFinite,
    StringToFloat,
    Not,
    Eq,
    Compare,
    Hash,
    Show,
    StringAppend,
    StringLength,
    StringCharAt,
    Substring,
    CharToInt,
    IntToChar,
    CharToString,
    BytesLength,
    BytesGet,
    BytesSlice,
    BytesAppend,
    StringToBytes,
    BytesToString,
    BytesFromArray,
    BytesToArray,
    ArrayNew,
    ArrayLength,
    ArrayGet,
    ArraySet,
    ArrayPush,
    RefNew,
    RefGet,
    RefSet,
    Print,
    Println,
    Eprint,
    Eprintln,
    ReadLine,
    ReadFile,
    WriteFile,
    ReadFileBytes,
    WriteFileBytes,
    AppendFile,
    ListDir,
    FileInfo,
    RealPath,
    Args,
    EnvVar,
    Cwd,
    Sleep,
    NowMs,
    WallMs,
    RandomSeed,
    NetResolve,
    TcpConnect,
    TcpListen,
    TcpAccept,
    TcpRead,
    TcpWrite,
    TcpShutdown,
    TcpClose,
    ListenerClose,
    ConnAddrs,
    ListenerAddr,
    TlsConnect,
    TlsRead,
    TlsWrite,
    TlsClose,
    TlsInfo,
    Exit,
    Panic,
    Scope,
    Spawn,
    Await,
    Cancel,
    Timeout,
    Race,
    Yield,
    Chan,
    Send,
    Recv,
    Close,
    Mutex,
    WithMutex,
    CatchFault,
    Within,
    /// A typed hole reached at run time (TH1): its argument is the hole's label; faults
    /// `eval.hole`. It has no surface name, so it is not in `PRIMS`.
    Hole,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Op {
    Const(Const),
    /// A constructor with fields (nullary constructors are `Const::Ctor`).
    Alloc {
        ctor: CtorId,
        fields: Vec<Var>,
    },
    /// Field `index` of a constructor, or captured variable `index` of a closure.
    Field {
        obj: Var,
        index: u32,
    },
    Call {
        fun: FunId,
        args: Vec<Var>,
    },
    /// Calls a closure with one argument: its function receives `[closure, arg]`.
    CallClosure {
        clo: Var,
        arg: Var,
    },
    /// `fun` takes `[closure, arg]`; `captured` become the closure's fields.
    MakeClosure {
        fun: FunId,
        captured: Vec<Var>,
    },
    /// A CAF's value, computed on first use.
    Global(GlobalId),
    Prim {
        prim: Prim,
        args: Vec<Var>,
        /// The array's element type at a direct `array-get` / `array-set!`; `Any` elsewhere (P3).
        elem: Elem,
    },
    /// Builds a Code value (quoted code); interpreter-only.
    Code {
        op: CodeOp,
        args: Vec<Var>,
    },
    /// Runs `body` (a thunk: a closure whose function ignores its argument) under a handler of
    /// `effect`. `clauses[i]` handles operation i: a curried closure of n_i + 1 arguments, the
    /// resumption last. `ret` maps the body's value (`None`: the identity). Consumes all of
    /// them; the result is the handle's value.
    Handle {
        effect: EffectId,
        body: Var,
        clauses: Vec<Var>,
        ret: Option<Var>,
    },
    /// Performs operation `index` of `effect` on `args` (n of them, none for `(-> R)`), consuming
    /// them. The result is the value the resumption is given.
    Perform {
        effect: EffectId,
        index: u32,
        args: Vec<Var>,
    },
}

/// What a code reference names. `name` resolves in the environment the code was quoted under
/// (a current name, or `Name#hash` for an old version).
#[derive(Debug, Clone, PartialEq)]
pub enum CodeRef {
    Term {
        def: (Hash, u32),
        name: String,
    },
    Ctor {
        ty: (Hash, u32),
        index: u32,
        name: String,
    },
}

/// Operations that build Code values (quoted code), interpreter-only. Every operation borrows its
/// arguments and returns a new Code value, except `Fresh`, which returns an Int id.
#[derive(Debug, Clone, PartialEq)]
pub enum CodeOp {
    /// A fresh binder id (an Int).
    Fresh,
    /// `[id]`: a variable.
    Var,
    /// `[value]`: a literal (Int, Char, Bool, Unit, String or Float value).
    Lit,
    /// A definition: index into `Program::code_refs`.
    Ref(u32),
    /// A builtin, by name.
    Builtin(String),
    /// `[args…]`: a constructor (`code_refs` index) applied to `n` codes.
    Ctor(u32),
    /// `[f, a]`
    App,
    /// `[id, body]`
    Lam,
    /// `[id, value, body]`
    Let,
    /// `[c, t, e]`
    If,
    /// `[scrut, pat₀, body₀, pat₁, body₁, …]`
    Match,
    PWild,
    /// `[id]`
    PBind,
    /// `[value]`
    PLit,
    /// `[sub-patterns…]`: a constructor pattern (`code_refs` index).
    PCtor(u32),
}

impl CodeOp {
    /// Whether the operation takes `args` arguments. Constructor arities are checked against
    /// the constructor table by the interpreter.
    pub fn arity(&self, args: usize) -> bool {
        match self {
            CodeOp::Fresh | CodeOp::PWild | CodeOp::Ref(_) | CodeOp::Builtin(_) => args == 0,
            CodeOp::Var | CodeOp::Lit | CodeOp::PBind | CodeOp::PLit => args == 1,
            CodeOp::App | CodeOp::Lam => args == 2,
            CodeOp::Let | CodeOp::If => args == 3,
            CodeOp::Match => args >= 3 && args % 2 == 1,
            CodeOp::Ctor(_) | CodeOp::PCtor(_) => true,
        }
    }

    /// The `code_refs` index this operation names, if any.
    pub fn code_ref(&self) -> Option<u32> {
        match self {
            CodeOp::Ref(k) | CodeOp::Ctor(k) | CodeOp::PCtor(k) => Some(*k),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Ret(Var),
    TailCall {
        fun: FunId,
        args: Vec<Var>,
    },
    TailCallClosure {
        clo: Var,
        arg: Var,
    },
    /// Branches on a constructor value's id (immediate or heap).
    SwitchTag {
        scrut: Var,
        arms: Vec<(CtorId, BlockId)>,
        default: Option<BlockId>,
    },
    /// Branches on an Int, a Char's scalar value, or a Bool (0 or 1).
    SwitchInt {
        scrut: Var,
        arms: Vec<(i64, BlockId)>,
        default: BlockId,
    },
    Jump {
        target: BlockId,
        args: Vec<Var>,
    },
    Unreachable,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Let(Var, Op),
    /// Adds a reference (no-op on immediates).
    Inc(Var),
    /// Drops a reference, freeing the object when none remain (no-op on immediates).
    Dec(Var),
}

impl Stmt {
    /// The variables this statement reads.
    pub fn uses(&self) -> Vec<Var> {
        match self {
            Stmt::Let(_, op) => op.uses(),
            Stmt::Inc(v) | Stmt::Dec(v) => vec![*v],
        }
    }

    /// The variable this statement defines.
    pub fn def(&self) -> Option<Var> {
        match self {
            Stmt::Let(v, _) => Some(*v),
            _ => None,
        }
    }
}

/// Where a node begins evaluating: before statement `pc` (the terminator when
/// `pc == stmts.len()`). `body`: the node is its function's body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Mark {
    pub pc: u32,
    pub node: NodeId,
    pub body: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub params: Vec<Var>,
    pub stmts: Vec<Stmt>,
    pub term: Term,
    /// The node each statement, then the terminator, was lowered from (`stmts.len() + 1`
    /// entries). Debug information only: nothing hashes or emits it.
    pub origins: Vec<NodeId>,
    /// Where nodes begin evaluating, sorted by pc, outer node first at one pc. Debug
    /// information only.
    pub marks: Vec<Mark>,
}

impl Block {
    /// A block without origins or marks (hand-built programs).
    pub fn new(params: Vec<Var>, stmts: Vec<Stmt>, term: Term) -> Block {
        let origins = vec![NO_NODE; stmts.len() + 1];
        Block {
            params,
            stmts,
            term,
            origins,
            marks: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Fun {
    /// A definition's name, or a derived name such as `len/fn2` or `add/curry1`.
    pub name: String,
    /// The definition this function belongs to: `expr` for the entry and its lambdas, and empty
    /// for a primitive's curry wrappers.
    pub def: String,
    pub params: Vec<Var>,
    /// Block 0 is the entry.
    pub blocks: Vec<Block>,
    /// Variables are `0..vars`.
    pub vars: u32,
    /// The definition faults in this function are reported against.
    pub origin: Option<(Hash, u32)>,
    /// Which binding site each variable holds; one variable may hold several
    /// (`(let ((y x)) …)`). Debug information only.
    pub binders: Vec<(Var, Binder)>,
    /// `letrec` member binding sites (LR1), whose value no variable holds directly:
    /// `(var, site, f)` says `var` holds a closure of the member's group, and the member's
    /// value is the closure of `f` over that closure's captures (the debugger re-makes it).
    /// Debug information only.
    pub members: Vec<(Var, Binder, FunId)>,
}

impl Fun {
    /// The node a frame stopped at `(block, pc)` is in: statement `pc - 1` (the one running or
    /// just run), or the block's first statement or terminator when `pc == 0`.
    pub fn origin_before(&self, block: BlockId, pc: usize) -> NodeId {
        let o = &self.blocks[block as usize].origins;
        o[pc.saturating_sub(1).min(o.len() - 1)]
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CtorInfo {
    /// The data type: `(group, member)`.
    pub ty: (Hash, u32),
    pub name: String,
    pub arity: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Global {
    pub name: String,
    /// A function without parameters that computes the value.
    pub init: FunId,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    pub ctors: Vec<CtorInfo>,
    /// The ids of the prelude's constructors, indexed by `PreludeCtor as usize` (empty only in
    /// hand-built test programs).
    pub prelude: Vec<CtorId>,
    pub funs: Vec<Fun>,
    pub globals: Vec<Global>,
    /// What `CodeOp::Ref`, `Ctor` and `PCtor` name.
    pub code_refs: Vec<CodeRef>,
    /// Takes no parameters; returns the program's value.
    pub entry: FunId,
    /// Every lowered definition's function or global, by `(group, index)`; `lower_extension`
    /// builds on it.
    pub members: BTreeMap<(Hash, u32), Lowered>,
    /// The user effects the program performs or handles, by `EffectId` (V7).
    pub effects: Vec<EffectInfo>,
    /// `%apply{m}`, for each m = n + 1 of an operation in `effects`: parameters `[clo, x1 … xm]`;
    /// it applies `clo` to x1 … xm in turn (m - 1 `CallClosure`s, then a `TailCallClosure`).
    /// The interpreter calls a clause through it (H28). Keyed by m.
    pub applies: BTreeMap<u32, FunId>,
    /// The canonical-via functions of the program's types (L1). Empty when no type in the
    /// program has one: the structural walks' unchanged fast path.
    pub canon: Vec<CanonInfo>,
    /// For each constructor id, the index in `canon` of its type's canonical function (`None`
    /// for a type without one). Empty exactly when `canon` is.
    pub ctor_canon: Vec<Option<u32>>,
    /// A 1-ary function applying each member a harness asked for (`Collected::add_applied`:
    /// generate-via functions), by member.
    pub applied: BTreeMap<(Hash, u32), FunId>,
}

/// A data type's canonical-via function (L1): a 1-ary function (the member itself, or a
/// wrapper `canon%T` when it is a CAF), and the type's generate-via function's name relative
/// to the type's namespace, which `show` prints (A7).
#[derive(Debug, Clone, PartialEq)]
pub struct CanonInfo {
    pub ty: (Hash, u32),
    pub fun: FunId,
    pub via: Option<String>,
}

/// What a definition was lowered to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lowered {
    /// A function of `arity` parameters (the definition's leading lambdas).
    Fun { id: FunId, arity: usize },
    /// A CAF: a global computed on first use.
    Caf(GlobalId),
}

impl Op {
    /// A prim with no static element type (`Elem::Any`): every prim but a direct array site.
    pub fn prim(prim: Prim, args: Vec<Var>) -> Op {
        Op::Prim {
            prim,
            args,
            elem: Elem::Any,
        }
    }

    /// The variables this operation reads.
    pub fn uses(&self) -> Vec<Var> {
        match self {
            Op::Const(_) | Op::Global(_) => vec![],
            Op::Alloc { fields: xs, .. }
            | Op::Call { args: xs, .. }
            | Op::MakeClosure { captured: xs, .. }
            | Op::Prim { args: xs, .. }
            | Op::Code { args: xs, .. }
            | Op::Perform { args: xs, .. } => xs.clone(),
            Op::Field { obj, .. } => vec![*obj],
            Op::CallClosure { clo, arg } => vec![*clo, *arg],
            Op::Handle {
                body, clauses, ret, ..
            } => std::iter::once(*body)
                .chain(clauses.iter().copied())
                .chain(*ret)
                .collect(),
        }
    }
}

impl Term {
    /// The variables this terminator reads.
    pub fn uses(&self) -> Vec<Var> {
        match self {
            Term::Ret(x) => vec![*x],
            Term::TailCall { args, .. } | Term::Jump { args, .. } => args.clone(),
            Term::TailCallClosure { clo, arg } => vec![*clo, *arg],
            Term::SwitchTag { scrut, .. } | Term::SwitchInt { scrut, .. } => vec![*scrut],
            Term::Unreachable => vec![],
        }
    }

    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Term::SwitchTag { arms, default, .. } => {
                arms.iter().map(|a| a.1).chain(*default).collect()
            }
            Term::SwitchInt { arms, default, .. } => {
                arms.iter().map(|a| a.1).chain([*default]).collect()
            }
            Term::Jump { target, .. } => vec![*target],
            _ => vec![],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn origin_before_is_the_statement_just_run_clamped_to_the_terminator() {
        let mut b = Block::new(vec![], vec![Stmt::Inc(0), Stmt::Inc(0)], Term::Ret(0));
        b.origins = vec![1, 2, 3];
        let f = Fun {
            name: "f".into(),
            def: "f".into(),
            params: vec![0],
            blocks: vec![b],
            vars: 1,
            origin: None,
            binders: vec![],
            members: vec![],
        };
        let at: Vec<NodeId> = (0..=4).map(|pc| f.origin_before(0, pc)).collect();
        assert_eq!(at, [1, 1, 2, 3, 3]);
    }
}

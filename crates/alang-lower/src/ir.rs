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
//!   - every argument of `Jump`.
//! - **Borrowing uses** leave the reference with the variable:
//!   - `Field`'s `obj`;
//!   - every argument of `Prim`;
//!   - the scrutinee of a switch.
//! - **No op both borrows and consumes the same variable.**
//! - **Results are always owned:**
//!   - `Call`, `CallClosure`, `Alloc` and `MakeClosure` return a fresh reference.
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

use alang_store::Hash;

pub type Var = u32;
pub type BlockId = u32;
pub type FunId = u32;
pub type GlobalId = u32;
pub type CtorId = u32;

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
    ReadFile,
    Args,
    Exit,
    Panic,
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
    },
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

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub params: Vec<Var>,
    pub stmts: Vec<Stmt>,
    pub term: Term,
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
    pub funs: Vec<Fun>,
    pub globals: Vec<Global>,
    /// Takes no parameters; returns the program's value.
    pub entry: FunId,
}

impl Op {
    /// The variables this operation reads.
    pub fn uses(&self) -> Vec<Var> {
        match self {
            Op::Const(_) | Op::Global(_) => vec![],
            Op::Alloc { fields: xs, .. }
            | Op::Call { args: xs, .. }
            | Op::MakeClosure { captured: xs, .. }
            | Op::Prim { args: xs, .. } => xs.clone(),
            Op::Field { obj, .. } => vec![*obj],
            Op::CallClosure { clo, arg } => vec![*clo, *arg],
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

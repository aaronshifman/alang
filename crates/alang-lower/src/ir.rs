//! Low IR: first-order functions over values, in ANF, as a control-flow graph whose blocks take
//! parameters (join points; they become phis in LLVM).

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
pub struct Block {
    pub params: Vec<Var>,
    pub stmts: Vec<(Var, Op)>,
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

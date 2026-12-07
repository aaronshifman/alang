//! Typed Core: the checked, name-resolved form of a definition.
//!
//! Types in Core are informational (the structural built-ins work on runtime tags, spec §5.3).
//! After checking, they refer to the definition's type parameters as `Gen(i)`, indexing
//! `CheckedDef::tyvars`. Rows in Core types are informational too: the finalizer erases them
//! (and user labels) to the closed empty row (H16), so nothing downstream relies on them.

use alang_syntax::Lit;

use crate::ty::Ty;

/// Identifies a local binder (parameter, pattern variable or `let`) within one checking session.
pub type LocalId = u32;

#[derive(Debug, Clone, PartialEq)]
pub enum Core {
    Lit(Lit),
    /// `inst`: the instantiation of the local's scheme (empty unless it is a generalized `let`).
    Local {
        id: LocalId,
        inst: Vec<Ty>,
    },
    Global {
        name: String,
        inst: Vec<Ty>,
    },
    Builtin {
        name: String,
        inst: Vec<Ty>,
    },
    /// A saturated constructor application. `index` is the constructor's runtime tag. `inst`
    /// instantiates the constructor's scheme variables (for ordinary constructors, those are the
    /// data type's parameters).
    Ctor {
        name: String,
        type_name: String,
        index: usize,
        inst: Vec<Ty>,
        args: Vec<Core>,
    },
    /// An operation of a user effect, as a value (H5). `inst` instantiates the effect's
    /// parameters.
    Op {
        effect: String,
        index: usize,
        inst: Vec<Ty>,
    },
    App(Box<Core>, Box<Core>),
    Lam {
        param: LocalId,
        param_ty: Ty,
        body: Box<Core>,
    },
    /// `tparams`: the binding's own type parameters when it is generalized, in the order of its
    /// scheme's variables; uses of `id` instantiate them.
    Let {
        id: LocalId,
        tparams: Vec<Ty>,
        value: Box<Core>,
        body: Box<Core>,
    },
    /// `(letrec …)` (LR1): every binding is in scope in every value and in `body`. Each value is
    /// a `Lam`. Inside the values the members are monomorphic (their uses have empty `inst`);
    /// in `body` each is generalized over its own `tparams`.
    LetRec {
        binds: Vec<RecBinding>,
        body: Box<Core>,
    },
    If(Box<Core>, Box<Core>, Box<Core>),
    Match {
        scrut: Box<Core>,
        scrut_ty: Ty,
        arms: Vec<CoreArm>,
    },
    /// `(quote e)`: the quoted expression, checked one stage up.
    Quote(Box<Core>),
    /// `(splice e)`: inside a quote, or as a definition's entire body (evaluated at build time).
    Splice(Box<Core>),
    /// A typed hole (TH1): faults `eval.hole` when evaluated. `index` is its 1-based number in
    /// the definition (`alang_syntax::Hole`).
    Hole {
        name: Option<String>,
        index: u32,
    },
    /// `(handle body clause… [return])` (H6). `inst` instantiates the effect's parameters.
    /// `clauses` has one entry per operation, in operation-index order, each the lambda chain
    /// `Lam(A1) … Lam(An) Lam(K) body` (`K` is the resumption). `ret` is `Lam(x) body`, or
    /// `None` for the identity.
    Handle {
        effect: String,
        inst: Vec<Ty>,
        body: Box<Core>,
        clauses: Vec<Core>,
        ret: Option<Box<Core>>,
    },
}

/// One `letrec` member: its binder, its own type parameters (as for `Let`), its type (in terms
/// of the definition's type parameters after finalizing), and its lambda.
#[derive(Debug, Clone, PartialEq)]
pub struct RecBinding {
    pub id: LocalId,
    pub tparams: Vec<Ty>,
    pub ty: Ty,
    pub value: Core,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CoreArm {
    pub pat: CPat,
    pub body: Core,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CPat {
    Wild,
    Bind(LocalId),
    Lit(Lit),
    Ctor {
        name: String,
        type_name: String,
        index: usize,
        fields: Vec<CPat>,
    },
}

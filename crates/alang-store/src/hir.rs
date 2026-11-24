//! The hashed IR: what a definition or data type *is*, independent of any names.

use alang_syntax::Lit;

use crate::hash::Hash;

#[derive(Debug, Clone, PartialEq)]
pub enum TyRef {
    Builtin(String),
    Data {
        group: Hash,
        index: u32,
    },
    /// The `i`-th member of the group being hashed.
    Local(u32),
}

#[derive(Debug, Clone, PartialEq)]
pub enum TermRef {
    Def {
        group: Hash,
        index: u32,
    },
    /// The `i`-th member of the group being hashed.
    Local(u32),
}

#[derive(Debug, Clone, PartialEq)]
pub enum HTy {
    Gen(u32),
    /// A quantified row variable: only a row's tail.
    RowGen(u32),
    Con(TyRef, Vec<HTy>),
    /// Argument, effect row, result.
    Fun(Box<HTy>, Box<HTy>, Box<HTy>),
    /// An effect row: label names in canonical order (`Labels::names`), and a tail.
    Row(Vec<String>, Option<Box<HTy>>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct HScheme {
    /// One flag per quantified variable: must it be instantiated with a first-order type?
    pub first_order: Vec<bool>,
    /// One flag per quantified variable: must it be instantiated with a sendable type? Same
    /// length as `first_order`.
    pub sendable: Vec<bool>,
    /// Number of quantified row variables; `RowGen(i)` in `ty`.
    pub rows: u32,
    pub ty: HTy,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HCtor {
    pub name: String,
    /// Number of the constructor scheme's variables; `Gen(i)` in `fields`/`result`.
    pub vars: u32,
    /// Number of the constructor scheme's row variables. Always 0 until data types get row
    /// parameters (V7); encoded so that adding them needs no new format.
    pub row_vars: u32,
    pub fields: Vec<HTy>,
    pub result: Vec<HTy>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HData {
    pub params: u32,
    /// Number of row parameters. Always 0 until V7; encoded so that adding them needs no new
    /// format.
    pub row_params: u32,
    /// The type's name, recorded only when it has no constructors; otherwise nothing
    /// distinguishes empty types.
    pub tag: Option<String>,
    pub ctors: Vec<HCtor>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum HCore {
    Lit(Lit),
    /// A de Bruijn index (0 = innermost binder) with the binder's instantiation.
    Var {
        index: u32,
        inst: Vec<HTy>,
    },
    Ref {
        target: TermRef,
        inst: Vec<HTy>,
    },
    Builtin {
        name: String,
        inst: Vec<HTy>,
    },
    Ctor {
        ty: TyRef,
        index: u32,
        inst: Vec<HTy>,
        args: Vec<HCore>,
    },
    App(Box<HCore>, Box<HCore>),
    Lam {
        param_ty: HTy,
        body: Box<HCore>,
    },
    /// `tparams`: definition-wide type-parameter indices quantified by this binding.
    Let {
        tparams: Vec<u32>,
        value: Box<HCore>,
        body: Box<HCore>,
    },
    If(Box<HCore>, Box<HCore>, Box<HCore>),
    Match {
        scrut: Box<HCore>,
        scrut_ty: HTy,
        arms: Vec<(HPat, HCore)>,
    },
    Quote(Box<HCore>),
    Splice(Box<HCore>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum HPat {
    Wild,
    Bind,
    Lit(Lit),
    Ctor {
        ty: TyRef,
        index: u32,
        fields: Vec<HPat>,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub struct HDef {
    pub scheme: HScheme,
    /// Definition-wide type parameters' first-order flags (`Gen(i)` in `body`).
    pub tyvars: Vec<bool>,
    /// The labels evaluating the definition performs (a non-value's; empty for values), in
    /// canonical order.
    pub effects: Vec<String>,
    pub body: HCore,
}

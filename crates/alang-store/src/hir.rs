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

/// A node of a definition's body: its position in [`HCore::preorder`]. Low IR origins and
/// source maps use it; it is never hashed.
pub type NodeId = u32;
/// No node (synthesized code, or code from no definition).
pub const NO_NODE: NodeId = u32::MAX;

/// A binding site: the `Lam` or `Let` node `node` (arm 0, index 0), or binder `index` (left to
/// right) of arm `arm` of the `Match` node `node`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Binder {
    pub node: NodeId,
    pub arm: u32,
    pub index: u32,
}

impl Binder {
    pub const NONE: Binder = Binder {
        node: NO_NODE,
        arm: 0,
        index: 0,
    };
}

impl HCore {
    /// Every node, parent first, children in evaluation-walk order: constructor arguments;
    /// an application's function, then its argument; a lambda's body; a let's value, then its
    /// body; if's condition, then, else; match's scrutinee, then each arm's body; a quote's or
    /// splice's inner expression. A node's index here is its `NodeId`. Iterative: member bodies
    /// can be deep.
    pub fn preorder(&self) -> Vec<&HCore> {
        let mut out = Vec::new();
        let mut stack = vec![self];
        while let Some(e) = stack.pop() {
            out.push(e);
            let at = stack.len();
            match e {
                HCore::Ctor { args, .. } => stack.extend(args.iter()),
                HCore::App(f, a) => stack.extend([&**f, &**a]),
                HCore::Lam { body, .. } => stack.push(body),
                HCore::Let { value, body, .. } => stack.extend([&**value, &**body]),
                HCore::If(a, b, c) => stack.extend([&**a, &**b, &**c]),
                HCore::Match { scrut, arms, .. } => {
                    stack.push(scrut);
                    stack.extend(arms.iter().map(|(_, b)| b));
                }
                HCore::Quote(b) | HCore::Splice(b) => stack.push(b),
                HCore::Lit(_) | HCore::Var { .. } | HCore::Ref { .. } | HCore::Builtin { .. } => {}
            }
            stack[at..].reverse();
        }
        out
    }
}

/// How many binders pattern `p` introduces (left to right).
pub fn pattern_binders(p: &HPat) -> u32 {
    match p {
        HPat::Bind => 1,
        HPat::Ctor { fields, .. } => fields.iter().map(pattern_binders).sum(),
        HPat::Wild | HPat::Lit(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preorder_numbers_nodes_parent_first_in_collect_order() {
        let lit = |n| HCore::Lit(Lit::Int(n));
        // (let (v 1) (if v 2 (match v (_ 3))))
        let e = HCore::Let {
            tparams: vec![],
            value: Box::new(lit(1)),
            body: Box::new(HCore::If(
                Box::new(HCore::Var {
                    index: 0,
                    inst: vec![],
                }),
                Box::new(lit(2)),
                Box::new(HCore::Match {
                    scrut: Box::new(HCore::Var {
                        index: 0,
                        inst: vec![],
                    }),
                    scrut_ty: HTy::Gen(0),
                    arms: vec![(HPat::Wild, lit(3))],
                }),
            )),
        };
        let order: Vec<String> = e
            .preorder()
            .iter()
            .map(|n| format!("{n:?}").chars().take(5).collect())
            .collect();
        assert_eq!(
            order,
            [
                "Let {", "Lit(I", "If(Va", "Var {", "Lit(I", "Match", "Var {", "Lit(I"
            ]
        );
        assert!(std::ptr::eq(e.preorder()[0], &e));
    }

    #[test]
    fn pattern_binders_counts_left_to_right() {
        let p = HPat::Ctor {
            ty: TyRef::Local(0),
            index: 0,
            fields: vec![
                HPat::Bind,
                HPat::Wild,
                HPat::Ctor {
                    ty: TyRef::Local(0),
                    index: 1,
                    fields: vec![HPat::Bind],
                },
            ],
        };
        assert_eq!(pattern_binders(&p), 2);
        assert_eq!(pattern_binders(&HPat::Lit(Lit::Unit)), 0);
    }
}

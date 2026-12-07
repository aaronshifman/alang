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
    /// An effect row: builtin label names in canonical order (`Labels::names`), user labels
    /// (sorted by effect hash when encoded, H11), and a tail.
    Row(Vec<String>, Vec<HLabel>, Option<Box<HTy>>),
}

/// A user effect label in a row: the effect's hash and its type arguments (H11).
#[derive(Debug, Clone, PartialEq)]
pub struct HLabel {
    pub effect: Hash,
    pub args: Vec<HTy>,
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
    /// The `RowGen`s that are task rows (H9), sorted. Encoded only when non-empty.
    pub task_rows: Vec<u32>,
    pub ty: HTy,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HCtor {
    pub name: String,
    /// Number of the constructor scheme's variables; `Gen(i)` in `fields`/`result`.
    pub vars: u32,
    /// Number of the constructor scheme's row variables: the type's row parameters (H10),
    /// `RowGen(j)` in `fields`/`result`.
    pub row_vars: u32,
    pub fields: Vec<HTy>,
    pub result: Vec<HTy>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HData {
    pub params: u32,
    /// Which parameters are rows, as a bit mask: bit i set means parameter i is a row (H10). 0
    /// for a type without row parameters, so its bytes are unchanged.
    pub row_params: u32,
    /// The type's name, recorded only when it has no constructors; otherwise nothing
    /// distinguishes empty types.
    pub tag: Option<String>,
    pub ctors: Vec<HCtor>,
    /// Its options (L1). Empty for a type without any, so its bytes are unchanged.
    pub options: HOptions,
}

/// A data type's options (L1): `opaque`, and its via functions' names relative to the
/// type's namespace (A1: their hashes would make a cycle).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HOptions {
    pub opaque: bool,
    pub generate_via: Option<String>,
    pub canonical_via: Option<String>,
}

impl HOptions {
    pub fn is_empty(&self) -> bool {
        !self.opaque && self.generate_via.is_none() && self.canonical_via.is_none()
    }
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
    /// `(letrec …)` (LR1), expression tag 14. The members are binders in order: inside every
    /// value and in `body`, member `j` of `n` is de Bruijn index `n - 1 - j` (plus any binders
    /// inside). `tparams` as for `Let`, per member; `ty` is the member's type.
    LetRec {
        binds: Vec<HRecBind>,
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
    /// An operation of a user effect, as a value (H5). `inst` instantiates the effect's
    /// parameters.
    Op {
        effect: Hash,
        index: u32,
        inst: Vec<HTy>,
    },
    /// A deep handler (H6): `clauses` has one lambda chain per operation, in operation order;
    /// `ret` is `Lam(x) body`, or `None` for the identity.
    Handle {
        effect: Hash,
        inst: Vec<HTy>,
        body: Box<HCore>,
        clauses: Vec<HCore>,
        ret: Option<Box<HCore>>,
    },
    /// A typed hole (TH1), expression tag 15 (`HOLE_TAG`): `?` (no name) or `?name`. `index` is
    /// its 1-based number in the definition, in the pre-order `view` prints.
    Hole {
        name: Option<String>,
        index: u32,
    },
}

/// The expression tag of [`HCore::Hole`] (TH1): the next free one after LR1's `LetRec` (14).
/// Shared by the encoder and the decoder.
pub(crate) const HOLE_TAG: u8 = 15;

/// One `letrec` member in the hashed IR.
#[derive(Debug, Clone, PartialEq)]
pub struct HRecBind {
    pub tparams: Vec<u32>,
    pub ty: HTy,
    pub value: HCore,
}

/// One operation of a stored effect: its name (relative to the effect's namespace), argument
/// types and result, with `Gen(i)` the effect's parameter i.
#[derive(Debug, Clone, PartialEq)]
pub struct HOp {
    pub name: String,
    pub params: Vec<HTy>,
    pub result: HTy,
}

/// A stored effect declaration (H11): its own group, with one member.
#[derive(Debug, Clone, PartialEq)]
pub struct HEffect {
    pub params: u32,
    pub ops: Vec<HOp>,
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

/// A binding site: the `Lam` or `Let` node `node` (arm 0, index 0), binder `index` (left to
/// right) of arm `arm` of the `Match` node `node`, or member `index` of the `LetRec` node `node`
/// (arm 0).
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
    /// body; a letrec's values in order, then its body; if's condition, then, else; match's
    /// scrutinee, then each arm's body; a quote's or splice's inner expression; a handle's body,
    /// then each clause in operation order, then its return clause. A node's index here is its
    /// `NodeId`. Iterative: member bodies can be deep.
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
                HCore::LetRec { binds, body } => {
                    stack.extend(binds.iter().map(|b| &b.value));
                    stack.push(body);
                }
                HCore::If(a, b, c) => stack.extend([&**a, &**b, &**c]),
                HCore::Match { scrut, arms, .. } => {
                    stack.push(scrut);
                    stack.extend(arms.iter().map(|(_, b)| b));
                }
                HCore::Quote(b) | HCore::Splice(b) => stack.push(b),
                HCore::Handle {
                    body, clauses, ret, ..
                } => {
                    stack.push(body);
                    stack.extend(clauses.iter());
                    stack.extend(ret.as_deref());
                }
                HCore::Lit(_)
                | HCore::Var { .. }
                | HCore::Ref { .. }
                | HCore::Builtin { .. }
                | HCore::Op { .. }
                | HCore::Hole { .. } => {}
            }
            stack[at..].reverse();
        }
        out
    }

    /// How many hole occurrences the expression holds (TH1).
    pub fn hole_count(&self) -> u32 {
        let n = self
            .preorder()
            .into_iter()
            .filter(|c| matches!(c, HCore::Hole { .. }))
            .count();
        u32::try_from(n).unwrap_or(u32::MAX)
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
    fn preorder_visits_a_handles_body_then_clauses_then_return() {
        let lit = |n| HCore::Lit(Lit::Int(n));
        let lam = |b| HCore::Lam {
            param_ty: HTy::Gen(0),
            body: Box::new(b),
        };
        let e = HCore::Handle {
            effect: Hash([1; 32]),
            inst: vec![],
            body: Box::new(HCore::Op {
                effect: Hash([1; 32]),
                index: 0,
                inst: vec![],
            }),
            clauses: vec![lam(lit(1)), lam(lit(2))],
            ret: Some(Box::new(lam(lit(3)))),
        };
        let order: Vec<String> = e
            .preorder()
            .iter()
            .map(|n| format!("{n:?}").chars().take(8).collect())
            .collect();
        assert_eq!(
            order,
            [
                "Handle {", "Op { eff", "Lam { pa", "Lit(Int(", "Lam { pa", "Lit(Int(", "Lam { pa",
                "Lit(Int("
            ]
        );
        let lits: Vec<_> = e
            .preorder()
            .into_iter()
            .filter_map(|n| match n {
                HCore::Lit(Lit::Int(i)) => Some(*i),
                _ => None,
            })
            .collect();
        assert_eq!(lits, [1, 2, 3]);
    }

    #[test]
    fn preorder_visits_a_letrecs_values_in_order_then_its_body() {
        let lit = |n| HCore::Lit(Lit::Int(n));
        let rec = |n| HRecBind {
            tparams: vec![],
            ty: HTy::Gen(0),
            value: HCore::Lam {
                param_ty: HTy::Gen(0),
                body: Box::new(lit(n)),
            },
        };
        let e = HCore::LetRec {
            binds: vec![rec(1), rec(2)],
            body: Box::new(lit(3)),
        };
        let order: Vec<String> = e
            .preorder()
            .iter()
            .map(|n| format!("{n:?}").chars().take(8).collect())
            .collect();
        assert_eq!(
            order,
            [
                "LetRec {", "Lam { pa", "Lit(Int(", "Lam { pa", "Lit(Int(", "Lit(Int("
            ]
        );
        let lits: Vec<_> = e
            .preorder()
            .into_iter()
            .filter_map(|n| match n {
                HCore::Lit(Lit::Int(i)) => Some(*i),
                _ => None,
            })
            .collect();
        assert_eq!(lits, [1, 2, 3]);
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

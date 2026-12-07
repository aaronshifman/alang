//! Eliminating a tail-resumptive handler from a conformance property (V8 §3 Proofs, §6), so
//! that the rest of the pipeline sees a pure first-order body.
//!
//! The fragment:
//! - the property is `(fn (x…) (H (fn () BODY)))`: stored as `Lam…(App(Ref H, Lam(BODY)))`,
//!   with `H` a stored definition referenced by hash (`TermRef::Def`) at instance `inst`;
//! - `H`'s stored body is `Lam th. Handle { effect, body: App(Var 0, Lit(Unit)), clauses, ret }`
//!   (H6: `clauses` has one lambda chain `Lam p1. … Lam pn. Lam k. CLAUSE` per operation, in
//!   operation order, the resume binder `k` last; `ret` is `Lam x. RET`, or `None` for the
//!   identity);
//! - every clause is tail-resumptive: `CLAUSE` is `App(Var k, E)` (`k` is index 0 there) and `E`
//!   mentions neither `k` nor `th`, performs no operation and holds no handler, quote, splice,
//!   `letrec` or polymorphic `let`;
//! - `RET`, when present, mentions only `x` (not `th`), under the same restrictions;
//! - every `Op { effect, index }` of the handled effect in BODY is the head of an application to
//!   exactly the operation's arguments (`unit` for an operation without any, as a call `(op)`
//!   is stored), BODY holds no handler, quote, splice or `letrec`, and no definition BODY
//!   references has the effect anywhere in its type (it would perform the operation where it
//!   cannot be seen). That type check mainly selects the message (`uses a handler in H`): the
//!   real backstop against an operation hidden in a helper is mono, which refuses any
//!   `HCore::Op` it reaches.
//!
//! For it, `handle (BODY) clauses ret` equals `ret[BODY']` (a deep handler whose clauses all
//! resume once, in tail position, with a value that needs nothing from the continuation), where
//! BODY' is BODY with each `App(…App(Op(effect, i), a1)…, an)` replaced by
//! `let p1 = a1 in … let pn = an in E_i` (arguments evaluated left to right, as the operation
//! would). The result is the property `Lam…(let x = BODY' in RET)` (or `Lam…(BODY')`), with the
//! thunk's binder beta-reduced away (its uses become `unit`), `H`'s type variables replaced by
//! `inst`, and `H`'s own-group references (`TermRef::Local`) made absolute.
//!
//! Anything else gives `None`: mono then refuses the property as it did before.

use alang_store::{HCore, HDef, HTy, Hash, TermRef, pattern_binders};
use alang_syntax::Lit;

/// The property `core` with its handler eliminated, or `None` outside the fragment (module doc).
/// `load` gives a stored definition by (group, index); `arities` an effect's operations'
/// argument counts, in operation order.
pub(crate) fn eliminate(
    core: &HCore,
    load: impl Fn(Hash, u32) -> Option<HDef>,
    arities: impl Fn(Hash) -> Option<Vec<u32>>,
) -> Option<HCore> {
    // The property's inputs.
    let mut lams = Vec::new();
    let mut e = core;
    while let HCore::Lam { param_ty, body } = e {
        lams.push(param_ty);
        e = body;
    }
    let HCore::App(f, thunk) = e else {
        return None;
    };
    let HCore::Ref {
        target: TermRef::Def { group, index },
        inst,
    } = &**f
    else {
        return None;
    };
    let HCore::Lam { body, .. } = &**thunk else {
        return None;
    };
    let h = load(*group, *index)?;
    if inst.len() != h.scheme.first_order.len() {
        return None;
    }
    let HCore::Lam { body: hbody, .. } = &h.body else {
        return None;
    };
    let HCore::Handle {
        effect,
        body: hb,
        clauses,
        ret,
        ..
    } = &**hbody
    else {
        return None;
    };
    match &**hb {
        HCore::App(t, u)
            if matches!(**t, HCore::Var { index: 0, .. })
                && matches!(**u, HCore::Lit(Lit::Unit)) => {}
        _ => return None,
    }
    let arities = arities(*effect)?;
    if arities.len() != clauses.len() {
        return None;
    }
    let inl = Inline {
        group: *group,
        inst,
    };
    let mut resumed = Vec::with_capacity(clauses.len());
    for (c, n) in clauses.iter().zip(&arities) {
        resumed.push(clause(&inl, c, *n)?);
    }
    let rw = Rewrite {
        effect: *effect,
        arities: &arities,
        resumed: &resumed,
        load: &load,
    };
    let mut out = rw.body(body, 0)?;
    if let Some(r) = ret {
        let HCore::Lam { body: r, .. } = &**r else {
            return None;
        };
        // `x` is index 0; anything further out is `th`.
        let r = inl.term(r, 0, 1)?;
        out = HCore::Let {
            tparams: Vec::new(),
            value: Box::new(out),
            body: Box::new(r),
        };
    }
    for t in lams.into_iter().rev() {
        out = HCore::Lam {
            param_ty: t.clone(),
            body: Box::new(out),
        };
    }
    Some(out)
}

/// Clause `c` of an operation with `n` arguments, as the `E` it resumes with, under `n` lets
/// binding the arguments (`p1` outermost): `Lam p1…pn. Lam k. App(Var k, E)` gives `E` with
/// `k` absent and `th` unused.
fn clause(inl: &Inline, c: &HCore, n: u32) -> Option<HCore> {
    let mut e = c;
    for _ in 0..=n {
        let HCore::Lam { body, .. } = e else {
            return None;
        };
        e = body;
    }
    let HCore::App(k, v) = e else {
        return None;
    };
    if !matches!(**k, HCore::Var { index: 0, .. }) {
        return None;
    }
    // In `E`, `k` is index 0 and `pn…p1` 1…n; under the lets `pn…p1` are 0…n-1.
    let v = inl.term(v, 1, n + 1)?;
    shift(&v, 0, -1)
}

/// What inlining a piece of `H` into the property needs: `H`'s group and the instance its type
/// variables take.
struct Inline<'a> {
    group: Hash,
    inst: &'a [HTy],
}

impl Inline<'_> {
    /// `e` (of `H`'s body) moved into the property: the free variables `lo..hi` kept, any other
    /// free variable refused; types instantiated, local references made absolute.
    fn term(&self, e: &HCore, lo: u32, hi: u32) -> Option<HCore> {
        self.go(e, 0, lo, hi)
    }

    fn go(&self, e: &HCore, d: u32, lo: u32, hi: u32) -> Option<HCore> {
        let tys = |ts: &[HTy]| ts.iter().map(|t| self.ty(t)).collect::<Option<Vec<_>>>();
        Some(match e {
            HCore::Lit(l) => HCore::Lit(l.clone()),
            HCore::Var { index, inst } => {
                if *index >= d && !(lo..hi).contains(&(index - d)) {
                    return None;
                }
                HCore::Var {
                    index: *index,
                    inst: tys(inst)?,
                }
            }
            HCore::Ref { target, inst } => HCore::Ref {
                target: match target {
                    TermRef::Local(i) => TermRef::Def {
                        group: self.group,
                        index: *i,
                    },
                    t => t.clone(),
                },
                inst: tys(inst)?,
            },
            HCore::Builtin { name, inst } => HCore::Builtin {
                name: name.clone(),
                inst: tys(inst)?,
            },
            HCore::Ctor {
                ty,
                index,
                inst,
                args,
            } => HCore::Ctor {
                ty: ty.clone(),
                index: *index,
                inst: tys(inst)?,
                args: args
                    .iter()
                    .map(|a| self.go(a, d, lo, hi))
                    .collect::<Option<_>>()?,
            },
            HCore::App(f, a) => HCore::App(
                Box::new(self.go(f, d, lo, hi)?),
                Box::new(self.go(a, d, lo, hi)?),
            ),
            HCore::Lam { param_ty, body } => HCore::Lam {
                param_ty: self.ty(param_ty)?,
                body: Box::new(self.go(body, d + 1, lo, hi)?),
            },
            HCore::Let {
                tparams,
                value,
                body,
            } if tparams.is_empty() => HCore::Let {
                tparams: Vec::new(),
                value: Box::new(self.go(value, d, lo, hi)?),
                body: Box::new(self.go(body, d + 1, lo, hi)?),
            },
            HCore::If(a, b, c) => HCore::If(
                Box::new(self.go(a, d, lo, hi)?),
                Box::new(self.go(b, d, lo, hi)?),
                Box::new(self.go(c, d, lo, hi)?),
            ),
            HCore::Match {
                scrut,
                scrut_ty,
                arms,
            } => HCore::Match {
                scrut: Box::new(self.go(scrut, d, lo, hi)?),
                scrut_ty: self.ty(scrut_ty)?,
                arms: arms
                    .iter()
                    .map(|(p, b)| Some((p.clone(), self.go(b, d + pattern_binders(p), lo, hi)?)))
                    .collect::<Option<_>>()?,
            },
            // A polymorphic let or letrec quantifies definition-wide type variables of `H`'s
            // numbering; an operation in a clause belongs to an outer handler.
            HCore::Let { .. }
            | HCore::LetRec { .. }
            | HCore::Hole { .. }
            | HCore::Quote(_)
            | HCore::Splice(_)
            | HCore::Op { .. }
            | HCore::Handle { .. } => return None,
        })
    }

    /// `t` with `H`'s type variables replaced by the instance; a row variable is refused.
    fn ty(&self, t: &HTy) -> Option<HTy> {
        Some(match t {
            HTy::Gen(i) => self.inst.get(*i as usize)?.clone(),
            HTy::RowGen(_) => return None,
            HTy::Con(r, args) => HTy::Con(
                r.clone(),
                args.iter().map(|a| self.ty(a)).collect::<Option<_>>()?,
            ),
            HTy::Fun(a, r, b) => HTy::Fun(
                Box::new(self.ty(a)?),
                Box::new(self.ty(r)?),
                Box::new(self.ty(b)?),
            ),
            HTy::Row(ls, us, tail) => HTy::Row(
                ls.clone(),
                us.iter()
                    .map(|u| {
                        Some(alang_store::HLabel {
                            effect: u.effect,
                            args: u.args.iter().map(|a| self.ty(a)).collect::<Option<_>>()?,
                        })
                    })
                    .collect::<Option<_>>()?,
                match tail {
                    Some(t) => Some(Box::new(self.ty(t)?)),
                    None => None,
                },
            ),
        })
    }
}

/// `e` with its free variables (index `>= cut`) moved by `by`; `None` if one would go negative.
fn shift(e: &HCore, cut: u32, by: i64) -> Option<HCore> {
    let go = |x: &HCore, c: u32| shift(x, c, by);
    Some(match e {
        HCore::Var { index, inst } if *index >= cut => HCore::Var {
            index: u32::try_from(i64::from(*index) + by).ok()?,
            inst: inst.clone(),
        },
        HCore::Var { .. }
        | HCore::Lit(_)
        | HCore::Ref { .. }
        | HCore::Builtin { .. }
        | HCore::Op { .. } => e.clone(),
        HCore::Ctor {
            ty,
            index,
            inst,
            args,
        } => HCore::Ctor {
            ty: ty.clone(),
            index: *index,
            inst: inst.clone(),
            args: args.iter().map(|a| go(a, cut)).collect::<Option<_>>()?,
        },
        HCore::App(f, a) => HCore::App(Box::new(go(f, cut)?), Box::new(go(a, cut)?)),
        HCore::Lam { param_ty, body } => HCore::Lam {
            param_ty: param_ty.clone(),
            body: Box::new(go(body, cut + 1)?),
        },
        HCore::Let {
            tparams,
            value,
            body,
        } => HCore::Let {
            tparams: tparams.clone(),
            value: Box::new(go(value, cut)?),
            body: Box::new(go(body, cut + 1)?),
        },
        HCore::If(a, b, c) => HCore::If(
            Box::new(go(a, cut)?),
            Box::new(go(b, cut)?),
            Box::new(go(c, cut)?),
        ),
        HCore::Match {
            scrut,
            scrut_ty,
            arms,
        } => HCore::Match {
            scrut: Box::new(go(scrut, cut)?),
            scrut_ty: scrut_ty.clone(),
            arms: arms
                .iter()
                .map(|(p, b)| Some((p.clone(), go(b, cut + pattern_binders(p))?)))
                .collect::<Option<_>>()?,
        },
        // Never built by the rewrite (refused in BODY and in clauses).
        HCore::LetRec { .. }
        | HCore::Hole { .. }
        | HCore::Quote(_)
        | HCore::Splice(_)
        | HCore::Handle { .. } => {
            return None;
        }
    })
}

/// The rewrite of BODY: the handled effect, its operations' arities, each clause's `E` (under
/// its argument lets), and how to load a referenced definition.
struct Rewrite<'a, L> {
    effect: Hash,
    arities: &'a [u32],
    resumed: &'a [HCore],
    load: &'a L,
}

impl<L: Fn(Hash, u32) -> Option<HDef>> Rewrite<'_, L> {
    /// BODY at depth `d` (binders inside BODY): the thunk's binder (index `d`) becomes `unit`,
    /// variables beyond it move in by one, and each operation becomes its clause.
    fn body(&self, e: &HCore, d: u32) -> Option<HCore> {
        Some(match e {
            HCore::Var { index, inst } => match index.cmp(&d) {
                std::cmp::Ordering::Less => e.clone(),
                std::cmp::Ordering::Equal => HCore::Lit(Lit::Unit),
                std::cmp::Ordering::Greater => HCore::Var {
                    index: index - 1,
                    inst: inst.clone(),
                },
            },
            HCore::Lit(_) | HCore::Builtin { .. } => e.clone(),
            HCore::Ref { target, .. } => {
                // A definition that might perform the effect would do so out of sight.
                if let TermRef::Def { group, index } = target {
                    let def = (self.load)(*group, *index)?;
                    if mentions(&def.scheme.ty, &self.effect) {
                        return None;
                    }
                }
                e.clone()
            }
            HCore::App(f, a) => {
                let mut args = vec![&**a];
                let mut h = &**f;
                while let HCore::App(f, a) = h {
                    args.push(&**a);
                    h = f;
                }
                if let HCore::Op { effect, index, .. } = h
                    && *effect == self.effect
                {
                    args.reverse();
                    return self.perform(*index, &args, d);
                }
                HCore::App(Box::new(self.body(f, d)?), Box::new(self.body(a, d)?))
            }
            // An operation of another effect is left for mono to refuse; this one's only as an
            // application.
            HCore::Op { effect, .. } if *effect == self.effect => return None,
            HCore::Op { .. } => e.clone(),
            HCore::Ctor {
                ty,
                index,
                inst,
                args,
            } => HCore::Ctor {
                ty: ty.clone(),
                index: *index,
                inst: inst.clone(),
                args: args
                    .iter()
                    .map(|a| self.body(a, d))
                    .collect::<Option<_>>()?,
            },
            HCore::Lam { param_ty, body } => HCore::Lam {
                param_ty: param_ty.clone(),
                body: Box::new(self.body(body, d + 1)?),
            },
            HCore::Let {
                tparams,
                value,
                body,
            } => HCore::Let {
                tparams: tparams.clone(),
                value: Box::new(self.body(value, d)?),
                body: Box::new(self.body(body, d + 1)?),
            },
            HCore::If(a, b, c) => HCore::If(
                Box::new(self.body(a, d)?),
                Box::new(self.body(b, d)?),
                Box::new(self.body(c, d)?),
            ),
            HCore::Match {
                scrut,
                scrut_ty,
                arms,
            } => HCore::Match {
                scrut: Box::new(self.body(scrut, d)?),
                scrut_ty: scrut_ty.clone(),
                arms: arms
                    .iter()
                    .map(|(p, b)| Some((p.clone(), self.body(b, d + pattern_binders(p))?)))
                    .collect::<Option<_>>()?,
            },
            HCore::LetRec { .. }
            | HCore::Hole { .. }
            | HCore::Quote(_)
            | HCore::Splice(_)
            | HCore::Handle { .. } => {
                return None;
            }
        })
    }

    /// Operation `i` applied to `args` at depth `d`: `let p1 = a1 in … let pn = an in E_i`.
    fn perform(&self, i: u32, args: &[&HCore], d: u32) -> Option<HCore> {
        let n = *self.arities.get(i as usize)?;
        // A call `(op)` of an operation without arguments is stored applied to `unit`.
        let args = match args {
            [HCore::Lit(Lit::Unit)] if n == 0 => &[],
            _ if args.len() == n as usize && n > 0 => args,
            _ => return None,
        };
        let mut vals = Vec::with_capacity(args.len());
        for (j, a) in args.iter().enumerate() {
            // Argument `j` sits under the `j` lets before it.
            vals.push(shift(&self.body(a, d)?, 0, j as i64)?);
        }
        let mut out = self.resumed[i as usize].clone();
        for v in vals.into_iter().rev() {
            out = HCore::Let {
                tparams: Vec::new(),
                value: Box::new(v),
                body: Box::new(out),
            };
        }
        Some(out)
    }
}

/// Whether type `t` mentions `effect` in any row.
fn mentions(t: &HTy, effect: &Hash) -> bool {
    match t {
        HTy::Gen(_) | HTy::RowGen(_) => false,
        HTy::Con(_, args) => args.iter().any(|a| mentions(a, effect)),
        HTy::Fun(a, r, b) => mentions(a, effect) || mentions(r, effect) || mentions(b, effect),
        HTy::Row(_, us, tail) => {
            us.iter()
                .any(|u| u.effect == *effect || u.args.iter().any(|a| mentions(a, effect)))
                || tail.as_deref().is_some_and(|t| mentions(t, effect))
        }
    }
}

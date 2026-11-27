//! Match compilation: arms → a decision tree of `switch-tag`, `switch-int` and equality tests,
//! column by column (Maranget-style), with each arm's body lowered once in a block that takes the
//! arm's binders as parameters.

use alang_store::{HCore, HPat, TyRef};
use alang_syntax::Lit;

use crate::LowerError;
use crate::builder::FnBuilder;
use crate::ir::*;
use crate::lower::{Bound, Cont, DefCtx, Lowerer, bind, branch_cont, constant};

/// A pattern whose binders are numbered left to right, the order in which the hashed IR binds them.
#[derive(Clone, Debug)]
enum P {
    Wild,
    Bind(usize),
    Lit(Lit),
    Ctor {
        ty: TyRef,
        index: u32,
        fields: Vec<P>,
    },
}

fn number(p: &HPat, next: &mut usize) -> P {
    match p {
        HPat::Wild => P::Wild,
        HPat::Bind => {
            *next += 1;
            P::Bind(*next - 1)
        }
        HPat::Lit(l) => P::Lit(l.clone()),
        HPat::Ctor { ty, index, fields } => P::Ctor {
            ty: ty.clone(),
            index: *index,
            fields: fields.iter().map(|f| number(f, next)).collect(),
        },
    }
}

/// Matches anything without binding: wildcards, binders and `unit`.
fn irrefutable(p: &P) -> bool {
    matches!(p, P::Wild | P::Bind(_) | P::Lit(Lit::Unit))
}

/// Literal equality as the runtime's `eq` sees it: floats by bits, every NaN one value (A23). The
/// NaN case only keeps this consistent with `Prim::Eq`: it is unreachable from source, since the
/// parser rejects float patterns (and a quote's pattern literals come from parsed source).
fn same_lit(a: &Lit, b: &Lit) -> bool {
    match (a, b) {
        (Lit::Float(x), Lit::Float(y)) => (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

fn int_key(l: &Lit) -> Result<i64, LowerError> {
    match l {
        Lit::Int(n) => Ok(*n),
        Lit::Char(c) => Ok(*c as i64),
        Lit::Bool(b) => Ok(*b as i64),
        _ => Err(LowerError::Internal("not a switch-int literal".into())),
    }
}

#[derive(Clone)]
struct Row {
    pats: Vec<P>,
    /// Binder number → the variable holding its value.
    binds: Vec<(usize, Var)>,
    arm: usize,
}

/// `row` without column `col`; a binder in that column is bound to `occ`.
fn without(mut row: Row, col: usize, occ: Var) -> Row {
    if let P::Bind(n) = row.pats.remove(col) {
        row.binds.push((n, occ));
    }
    row
}

fn without_col(occs: &[Var], col: usize) -> Vec<Var> {
    occs.iter()
        .enumerate()
        .filter(|(i, _)| *i != col)
        .map(|(_, v)| *v)
        .collect()
}

struct Matcher {
    /// Each arm's binder count.
    binders: Vec<usize>,
    /// Each arm's body block and its parameters, created when first reached.
    blocks: Vec<Option<(BlockId, Vec<Var>)>>,
}

impl Matcher {
    fn arm_block(&mut self, fb: &mut FnBuilder, arm: usize) -> BlockId {
        if let Some((b, _)) = &self.blocks[arm] {
            return *b;
        }
        let (b, ps) = fb.block(self.binders[arm]);
        self.blocks[arm] = Some((b, ps));
        b
    }
}

impl Lowerer<'_> {
    pub(crate) fn match_expr(
        &mut self,
        fb: &mut FnBuilder,
        cx: &DefCtx,
        scope: &mut Vec<Bound>,
        node: &HCore,
        cont: Cont,
    ) -> Result<Option<Var>, LowerError> {
        let HCore::Match { scrut, arms, .. } = node else {
            return Err(LowerError::Internal("match_expr of a non-match".into()));
        };
        let s = self.value(fb, cx, scope, scrut)?;
        let (bcont, join) = branch_cont(fb, cont);
        let mut m = Matcher {
            binders: Vec::new(),
            blocks: vec![None; arms.len()],
        };
        let mut rows = Vec::new();
        for (i, (p, _)) in arms.iter().enumerate() {
            let mut n = 0;
            let p = number(p, &mut n);
            m.binders.push(n);
            rows.push(Row {
                pats: vec![p],
                binds: vec![],
                arm: i,
            });
        }
        self.tree(fb, &mut m, vec![s], rows)?;
        for (i, entry) in m.blocks.iter().enumerate() {
            if let Some((b, params)) = entry {
                fb.switch_to(*b);
                let mark = scope.len();
                for (j, v) in params.iter().enumerate() {
                    bind(fb, scope, *v, cx.nodes.site(node, i as u32, j as u32));
                }
                let r = self.expr(fb, cx, scope, &arms[i].1, bcont);
                scope.truncate(mark);
                r?;
            }
        }
        Ok(join.map(|(j, v)| {
            fb.switch_to(j);
            v
        }))
    }

    /// Emits the decision tree for `rows` over the values `occs`, ending the current block.
    fn tree(
        &mut self,
        fb: &mut FnBuilder,
        m: &mut Matcher,
        occs: Vec<Var>,
        rows: Vec<Row>,
    ) -> Result<(), LowerError> {
        let Some(first) = rows.first() else {
            // The checker proved this case impossible (for example a GADT constructor).
            fb.terminate(Term::Unreachable);
            return Ok(());
        };
        let Some(col) = first.pats.iter().position(|p| !irrefutable(p)) else {
            let mut binds = first.binds.clone();
            for (p, o) in first.pats.iter().zip(&occs) {
                if let P::Bind(n) = p {
                    binds.push((*n, *o));
                }
            }
            binds.sort_by_key(|b| b.0);
            let target = m.arm_block(fb, first.arm);
            fb.terminate(Term::Jump {
                target,
                args: binds.into_iter().map(|b| b.1).collect(),
            });
            return Ok(());
        };
        match first.pats[col].clone() {
            P::Ctor { ty, .. } => self.ctor_switch(fb, m, &occs, col, rows, &ty),
            P::Lit(Lit::Int(_) | Lit::Char(_) | Lit::Bool(_)) => {
                self.int_switch(fb, m, &occs, col, rows)
            }
            P::Lit(v) => self.eq_test(fb, m, &occs, col, rows, v),
            P::Wild | P::Bind(_) => Err(LowerError::Internal(
                "an irrefutable column was chosen".into(),
            )),
        }
    }

    fn ctor_switch(
        &mut self,
        fb: &mut FnBuilder,
        m: &mut Matcher,
        occs: &[Var],
        col: usize,
        rows: Vec<Row>,
        ty: &TyRef,
    ) -> Result<(), LowerError> {
        let occ = occs[col];
        let mut seen: Vec<u32> = Vec::new();
        for r in &rows {
            if let P::Ctor { index, .. } = &r.pats[col]
                && !seen.contains(index)
            {
                seen.push(*index);
            }
        }
        let total = self.ctors.of_type(ty)?.len();
        let mut arms = Vec::new();
        // (block, Some(field count) for a constructor branch / None for the default, rows)
        let mut branches: Vec<(BlockId, Option<usize>, Vec<Row>)> = Vec::new();
        for c in &seen {
            let id = self.ctors.id(ty, *c)?;
            let arity = self.ctors.infos[id as usize].arity as usize;
            let (b, _) = fb.block(0);
            arms.push((id, b));
            let sub = rows
                .iter()
                .filter_map(|r| match &r.pats[col] {
                    P::Ctor { index, fields, .. } if index == c => {
                        let mut r = r.clone();
                        r.pats.splice(col..=col, fields.iter().cloned());
                        Some(r)
                    }
                    P::Ctor { .. } => None,
                    _ => {
                        let mut r = without(r.clone(), col, occ);
                        r.pats.splice(col..col, std::iter::repeat_n(P::Wild, arity));
                        Some(r)
                    }
                })
                .collect();
            branches.push((b, Some(arity), sub));
        }
        let default = if seen.len() < total {
            let (b, _) = fb.block(0);
            let sub = rows
                .iter()
                .filter(|r| !matches!(r.pats[col], P::Ctor { .. }))
                .map(|r| without(r.clone(), col, occ))
                .collect();
            branches.push((b, None, sub));
            Some(b)
        } else {
            None
        };
        fb.terminate(Term::SwitchTag {
            scrut: occ,
            arms,
            default,
        });
        for (b, arity, sub) in branches {
            fb.switch_to(b);
            let o = match arity {
                None => without_col(occs, col),
                Some(n) => {
                    let mut o = occs.to_vec();
                    let fields: Vec<Var> = (0..n)
                        .map(|i| {
                            fb.emit(Op::Field {
                                obj: occ,
                                index: i as u32,
                            })
                        })
                        .collect();
                    o.splice(col..=col, fields);
                    o
                }
            };
            self.tree(fb, m, o, sub)?;
        }
        Ok(())
    }

    fn int_switch(
        &mut self,
        fb: &mut FnBuilder,
        m: &mut Matcher,
        occs: &[Var],
        col: usize,
        rows: Vec<Row>,
    ) -> Result<(), LowerError> {
        let occ = occs[col];
        let mut seen: Vec<i64> = Vec::new();
        for r in &rows {
            if let P::Lit(l) = &r.pats[col] {
                let k = int_key(l)?;
                if !seen.contains(&k) {
                    seen.push(k);
                }
            }
        }
        let mut arms = Vec::new();
        let mut branches = Vec::new();
        for k in &seen {
            let (b, _) = fb.block(0);
            arms.push((*k, b));
            let mut sub = Vec::new();
            for r in &rows {
                let keep = match &r.pats[col] {
                    P::Lit(l) => int_key(l)? == *k,
                    _ => true,
                };
                if keep {
                    sub.push(without(r.clone(), col, occ));
                }
            }
            branches.push((b, sub));
        }
        let (d, _) = fb.block(0);
        let sub = rows
            .iter()
            .filter(|r| !matches!(r.pats[col], P::Lit(_)))
            .map(|r| without(r.clone(), col, occ))
            .collect();
        branches.push((d, sub));
        fb.terminate(Term::SwitchInt {
            scrut: occ,
            arms,
            default: d,
        });
        let o = without_col(occs, col);
        for (b, sub) in branches {
            fb.switch_to(b);
            self.tree(fb, m, o.clone(), sub)?;
        }
        Ok(())
    }

    /// String and Float literals: test equality with one value, then continue with the rest.
    fn eq_test(
        &mut self,
        fb: &mut FnBuilder,
        m: &mut Matcher,
        occs: &[Var],
        col: usize,
        rows: Vec<Row>,
        v: Lit,
    ) -> Result<(), LowerError> {
        let occ = occs[col];
        let k = fb.emit(Op::Const(constant(&v)));
        let t = fb.emit(Op::Prim {
            prim: Prim::Eq,
            args: vec![occ, k],
        });
        let (yes, _) = fb.block(0);
        let (no, _) = fb.block(0);
        fb.terminate(Term::SwitchInt {
            scrut: t,
            arms: vec![(1, yes)],
            default: no,
        });
        let ys: Vec<Row> = rows
            .iter()
            .filter(|r| match &r.pats[col] {
                P::Lit(l) => same_lit(l, &v),
                _ => true,
            })
            .map(|r| without(r.clone(), col, occ))
            .collect();
        let ns: Vec<Row> = rows
            .into_iter()
            .filter(|r| !matches!(&r.pats[col], P::Lit(l) if same_lit(l, &v)))
            .collect();
        fb.switch_to(yes);
        self.tree(fb, m, without_col(occs, col), ys)?;
        fb.switch_to(no);
        self.tree(fb, m, occs.to_vec(), ns)
    }
}

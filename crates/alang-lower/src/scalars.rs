//! Which variables always hold an Int, Bool, Char or Unit word (P1). The native emitter skips
//! their reference counting, compares them with `icmp`, and stores them into arrays without
//! counting.
//!
//! The analysis assumes a **closed** program: the whole of `emit`'s input. A function that only
//! direct calls enter learns its parameters' facts from every call site. The interpreter, which
//! calls members directly, must not use it.

use crate::ir::*;

/// For each function and variable: whether the variable always holds a scalar word (an Int,
/// Bool, Char or Unit; not a nullary constructor, whose `eq` may run a canonical function).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Scalars(Vec<Vec<bool>>);

impl Scalars {
    pub fn get(&self, f: FunId, v: Var) -> bool {
        self.0
            .get(f as usize)
            .and_then(|vs| vs.get(v as usize))
            .copied()
            .unwrap_or(false)
    }
}

fn clear(slot: &mut bool, changed: &mut bool) {
    if *slot {
        *slot = false;
        *changed = true;
    }
}

/// Parameter `params[k]` of function `to` loses its fact when argument `args[k]` (a variable of
/// function `from`) has none.
fn flow(
    s: &mut [Vec<bool>],
    from: usize,
    args: &[Var],
    to: usize,
    params: &[Var],
    changed: &mut bool,
) {
    for (a, q) in args.iter().zip(params) {
        if !s[from][*a as usize] {
            clear(&mut s[to][*q as usize], changed);
        }
    }
}

/// The greatest fixpoint. Every variable starts scalar and every function starts returning a
/// scalar; a fact is dropped when its definition, a call site or a jump contradicts it. Facts
/// only fall, so this ends, and the result justifies every claim it makes.
pub fn scalars(p: &Program) -> Scalars {
    let n = p.funs.len();
    // Functions something other than a direct call can enter: their parameters are unknown.
    let mut open = vec![false; n];
    let mut mark = |f: FunId| {
        if let Some(o) = open.get_mut(f as usize) {
            *o = true;
        }
    };
    mark(p.entry);
    p.globals.iter().for_each(|g| mark(g.init));
    p.canon.iter().for_each(|c| mark(c.fun));
    p.applies
        .values()
        .chain(p.applied.values())
        .for_each(|&f| mark(f));
    for st in p.funs.iter().flat_map(|f| &f.blocks).flat_map(|b| &b.stmts) {
        if let Stmt::Let(_, Op::MakeClosure { fun, .. }) = st {
            mark(*fun);
        }
    }
    let mut s: Vec<Vec<bool>> = p.funs.iter().map(|f| vec![true; f.vars as usize]).collect();
    let mut ret = vec![true; n];
    for (i, f) in p.funs.iter().enumerate() {
        if open[i] {
            for &v in &f.params {
                s[i][v as usize] = false;
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (i, f) in p.funs.iter().enumerate() {
            for b in &f.blocks {
                for st in &b.stmts {
                    let Stmt::Let(v, op) = st else { continue };
                    let fact = match op {
                        Op::Const(c) => matches!(
                            c,
                            Const::Int(_) | Const::Char(_) | Const::Bool(_) | Const::Unit
                        ),
                        Op::Prim { prim, elem, .. } => {
                            prim.scalar_result()
                                || (*prim == Prim::ArrayGet
                                    && matches!(elem, Elem::Bool | Elem::Char | Elem::Imm))
                        }
                        Op::Call { fun, .. } => ret[*fun as usize],
                        _ => false,
                    };
                    if !fact {
                        clear(&mut s[i][*v as usize], &mut changed);
                    }
                    if let Op::Call { fun, args } = op {
                        let to = *fun as usize;
                        flow(&mut s, i, args, to, &p.funs[to].params, &mut changed);
                    }
                }
                match &b.term {
                    Term::Ret(x) => {
                        if !s[i][*x as usize] {
                            clear(&mut ret[i], &mut changed);
                        }
                    }
                    Term::TailCall { fun, args } => {
                        let to = *fun as usize;
                        if !ret[to] {
                            clear(&mut ret[i], &mut changed);
                        }
                        flow(&mut s, i, args, to, &p.funs[to].params, &mut changed);
                    }
                    Term::TailCallClosure { .. } => clear(&mut ret[i], &mut changed),
                    Term::Jump { target, args } => {
                        let params = &f.blocks[*target as usize].params;
                        flow(&mut s, i, args, i, params, &mut changed);
                    }
                    _ => {}
                }
            }
        }
    }
    Scalars(s)
}

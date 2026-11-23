//! Well-formedness of Low IR: every use is dominated by its definition, and ids and arities agree.

use std::collections::HashSet;

use crate::ir::*;

impl Program {
    pub fn validate(&self) -> Result<(), String> {
        let entry = self
            .funs
            .get(self.entry as usize)
            .ok_or("the entry is out of range")?;
        if !entry.params.is_empty() {
            return Err("the entry takes parameters".into());
        }
        for g in &self.globals {
            let f = self
                .funs
                .get(g.init as usize)
                .ok_or_else(|| format!("global `{}` has no initializer", g.name))?;
            if !f.params.is_empty() {
                return Err(format!("the initializer of `{}` takes parameters", g.name));
            }
        }
        for f in &self.funs {
            self.check_fun(f)
                .map_err(|e| format!("in `{}`: {e}", f.name))?;
        }
        Ok(())
    }

    fn check_fun(&self, f: &Fun) -> Result<(), String> {
        let n = f.blocks.len();
        if n == 0 {
            return Err("no blocks".into());
        }
        let succ: Vec<Vec<BlockId>> = f.blocks.iter().map(|b| b.term.successors()).collect();
        for (i, s) in succ.iter().enumerate() {
            if let Some(t) = s.iter().find(|t| **t as usize >= n) {
                return Err(format!("block {i} branches to missing block {t}"));
            }
        }
        let dom = dominators(&succ);
        // Where each variable is defined: (block, position). Function parameters sit at
        // (0, 0); statement `i` of a block defines at position `i + 1`.
        let mut def: Vec<Option<(usize, usize)>> = vec![None; f.vars as usize];
        let mut define = |v: Var, at: (usize, usize)| -> Result<(), String> {
            let slot = def
                .get_mut(v as usize)
                .ok_or_else(|| format!("variable {v} is out of range"))?;
            if slot.is_some() {
                return Err(format!("variable {v} is defined twice"));
            }
            *slot = Some(at);
            Ok(())
        };
        for p in &f.params {
            define(*p, (0, 0))?;
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            for p in &b.params {
                define(*p, (bi, 0))?;
            }
            for (si, (v, _)) in b.stmts.iter().enumerate() {
                define(*v, (bi, si + 1))?;
            }
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            let visible = |v: Var, pos: usize| -> Result<(), String> {
                match def.get(v as usize).copied().flatten() {
                    Some((db, dp))
                        if (db == bi && dp <= pos) || (db != bi && dom[bi].contains(&db)) =>
                    {
                        Ok(())
                    }
                    _ => Err(format!(
                        "block {bi} uses variable {v} where it is not defined"
                    )),
                }
            };
            for (si, (_, op)) in b.stmts.iter().enumerate() {
                for u in op.uses() {
                    visible(u, si)?;
                }
                self.check_op(op)?;
            }
            for u in b.term.uses() {
                visible(u, b.stmts.len())?;
            }
            self.check_term(f, &b.term)?;
        }
        Ok(())
    }

    fn check_op(&self, op: &Op) -> Result<(), String> {
        match op {
            Op::Const(Const::Ctor(c)) => self.check_ctor(*c, 0),
            Op::Alloc { ctor, fields } => self.check_ctor(*ctor, fields.len()),
            Op::Call { fun, args } => self.check_arity(*fun, args.len()),
            Op::MakeClosure { fun, .. } => self.check_arity(*fun, 2),
            Op::Global(g) if *g as usize >= self.globals.len() => {
                Err(format!("global {g} is out of range"))
            }
            Op::Prim { prim, args } if prim.arity() != args.len() => Err(format!(
                "{prim:?} takes {} arguments, not {}",
                prim.arity(),
                args.len()
            )),
            _ => Ok(()),
        }
    }

    fn check_term(&self, f: &Fun, t: &Term) -> Result<(), String> {
        match t {
            Term::TailCall { fun, args } => self.check_arity(*fun, args.len()),
            Term::Jump { target, args } => {
                let p = f.blocks[*target as usize].params.len();
                if p == args.len() {
                    Ok(())
                } else {
                    Err(format!(
                        "a jump to block {target} passes {} values, not {p}",
                        args.len()
                    ))
                }
            }
            Term::SwitchTag { arms, .. } => arms.iter().try_for_each(|(c, _)| {
                if (*c as usize) < self.ctors.len() {
                    Ok(())
                } else {
                    Err(format!("constructor {c} is out of range"))
                }
            }),
            _ => Ok(()),
        }
    }

    fn check_ctor(&self, c: CtorId, fields: usize) -> Result<(), String> {
        let info = self
            .ctors
            .get(c as usize)
            .ok_or_else(|| format!("constructor {c} is out of range"))?;
        if info.arity as usize == fields {
            Ok(())
        } else {
            Err(format!(
                "constructor `{}` has {} fields, not {fields}",
                info.name, info.arity
            ))
        }
    }

    fn check_arity(&self, fun: FunId, args: usize) -> Result<(), String> {
        let f = self
            .funs
            .get(fun as usize)
            .ok_or_else(|| format!("function {fun} is out of range"))?;
        if f.params.len() == args {
            Ok(())
        } else {
            Err(format!(
                "`{}` takes {} arguments, not {args}",
                f.name,
                f.params.len()
            ))
        }
    }
}

/// `dom[b]`: the blocks that dominate `b` (including `b`). Block 0 is the entry, and an
/// unreachable block is dominated only by itself.
fn dominators(succ: &[Vec<BlockId>]) -> Vec<HashSet<usize>> {
    let n = succ.len();
    let mut preds = vec![Vec::new(); n];
    for (b, s) in succ.iter().enumerate() {
        for t in s {
            preds[*t as usize].push(b);
        }
    }
    let mut dom: Vec<HashSet<usize>> = vec![(0..n).collect(); n];
    dom[0] = HashSet::from([0]);
    for (b, d) in dom.iter_mut().enumerate().skip(1) {
        if preds[b].is_empty() {
            *d = HashSet::from([b]);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            if preds[b].is_empty() {
                continue;
            }
            let mut new: Option<HashSet<usize>> = None;
            for p in &preds[b] {
                new = Some(match new {
                    None => dom[*p].clone(),
                    Some(s) => s.intersection(&dom[*p]).copied().collect(),
                });
            }
            let mut new = new.unwrap_or_default();
            new.insert(b);
            if new != dom[b] {
                dom[b] = new;
                changed = true;
            }
        }
    }
    dom
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(params: Vec<Var>, stmts: Vec<(Var, Op)>, term: Term) -> Block {
        Block {
            params,
            stmts,
            term,
        }
    }

    fn prog(blocks: Vec<Block>, vars: u32) -> Program {
        Program {
            ctors: vec![],
            funs: vec![Fun {
                name: "f".into(),
                params: vec![],
                blocks,
                vars,
                origin: None,
            }],
            globals: vec![],
            entry: 0,
        }
    }

    /// `if true then 1 else 2`, joined: block 0 switches, blocks 1 and 2 jump to block 3.
    fn diamond(join_arg: Var) -> Program {
        prog(
            vec![
                block(
                    vec![],
                    vec![(0, Op::Const(Const::Bool(true)))],
                    Term::SwitchInt {
                        scrut: 0,
                        arms: vec![(1, 1)],
                        default: 2,
                    },
                ),
                block(
                    vec![],
                    vec![(1, Op::Const(Const::Int(1)))],
                    Term::Jump {
                        target: 3,
                        args: vec![1],
                    },
                ),
                block(
                    vec![],
                    vec![(2, Op::Const(Const::Int(2)))],
                    Term::Jump {
                        target: 3,
                        args: vec![join_arg],
                    },
                ),
                block(vec![3], vec![], Term::Ret(3)),
            ],
            4,
        )
    }

    #[test]
    fn accepts_a_diamond() {
        diamond(2).validate().unwrap();
    }

    #[test]
    fn rejects_a_use_from_a_sibling_branch() {
        // Block 2 uses variable 1, which only block 1 defines.
        let e = diamond(1).validate().unwrap_err();
        assert!(e.contains("variable 1"), "{e}");
    }

    #[test]
    fn rejects_use_before_definition_and_bad_arities() {
        let p = prog(
            vec![block(
                vec![],
                vec![
                    (
                        0,
                        Op::Prim {
                            prim: Prim::Not,
                            args: vec![1],
                        },
                    ),
                    (1, Op::Const(Const::Bool(true))),
                ],
                Term::Ret(0),
            )],
            2,
        );
        assert!(p.validate().unwrap_err().contains("variable 1"));
        let p = prog(
            vec![block(
                vec![],
                vec![(
                    0,
                    Op::Prim {
                        prim: Prim::Add,
                        args: vec![],
                    },
                )],
                Term::Ret(0),
            )],
            1,
        );
        assert!(p.validate().unwrap_err().contains("Add"));
        let mut p = diamond(2);
        p.funs[0].blocks[1].term = Term::Jump {
            target: 3,
            args: vec![],
        };
        assert!(p.validate().unwrap_err().contains("passes 0"));
        let p = prog(
            vec![
                block(vec![], vec![(0, Op::Const(Const::Int(1)))], Term::Ret(0)),
                block(vec![], vec![], Term::Ret(0)),
            ],
            1,
        );
        // Block 1 is unreachable, so nothing dominates it, and it may not use variable 0.
        assert!(p.validate().is_err());
        let p = prog(
            vec![block(
                vec![],
                vec![(0, Op::Const(Const::Int(1))), (0, Op::Const(Const::Int(2)))],
                Term::Ret(0),
            )],
            1,
        );
        assert!(p.validate().unwrap_err().contains("twice"));
    }
}

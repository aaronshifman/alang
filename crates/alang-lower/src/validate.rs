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
        // A clause of n arguments is called through `%apply{n + 1}`.
        for e in &self.effects {
            for (op, n) in &e.ops {
                let m = n + 1;
                let a = self.applies.get(&m).ok_or_else(|| {
                    format!("`{}.{op}` needs `%apply{m}`, which is missing", e.name)
                })?;
                self.check_arity(*a, m as usize + 1)
                    .map_err(|err| format!("`%apply{m}`: {err}"))?;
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
        if let Some(i) = succ.iter().position(|s| s.contains(&0)) {
            return Err(format!("block {i} branches to the entry block 0"));
        }
        if !f.blocks[0].params.is_empty() {
            return Err("the entry block 0 takes parameters".into());
        }
        for (i, b) in f.blocks.iter().enumerate() {
            if b.origins.len() != b.stmts.len() + 1 {
                return Err(format!(
                    "block {i} has {} origins for {} statements",
                    b.origins.len(),
                    b.stmts.len()
                ));
            }
            let sorted = b.marks.windows(2).all(|w| w[0].pc <= w[1].pc);
            if !sorted || b.marks.iter().any(|m| m.pc as usize > b.stmts.len()) {
                return Err(format!("block {i} has a mark out of order or range"));
            }
        }
        if let Some((v, _)) = f.binders.iter().find(|(v, _)| *v >= f.vars) {
            return Err(format!("binder variable {v} is out of range"));
        }
        for &(v, _, fun) in &f.members {
            if v >= f.vars {
                return Err(format!("letrec member variable {v} is out of range"));
            }
            // The debugger makes a closure of `fun` (as `MakeClosure` does).
            self.check_arity(fun, 2)
                .map_err(|e| format!("letrec member: {e}"))?;
        }
        let reach = reachable(&succ);
        let dom = dominators(&succ, &reach);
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
            for (si, s) in b.stmts.iter().enumerate() {
                if let Some(v) = s.def() {
                    define(v, (bi, si + 1))?;
                }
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
            for (si, s) in b.stmts.iter().enumerate() {
                if reach[bi] {
                    for u in s.uses() {
                        visible(u, si)?;
                    }
                }
                if let Stmt::Let(_, op) = s {
                    self.check_op(op)?;
                }
            }
            if reach[bi] {
                for u in b.term.uses() {
                    visible(u, b.stmts.len())?;
                }
            }
            self.check_term(f, &b.term)?;
        }
        // The RC pass relies on every switch target having exactly one predecessor.
        let mut incoming = vec![0usize; n];
        for b in &f.blocks {
            for t in b.term.successors() {
                incoming[t as usize] += 1;
            }
        }
        for b in &f.blocks {
            if let Term::SwitchTag { .. } | Term::SwitchInt { .. } = b.term {
                for t in b.term.successors() {
                    if incoming[t as usize] != 1 {
                        return Err(format!(
                            "block {t} is a switch target with {} incoming edges",
                            incoming[t as usize]
                        ));
                    }
                }
            }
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
            Op::Prim { prim, args, .. } if prim.arity() != args.len() => Err(format!(
                "{prim:?} takes {} arguments, not {}",
                prim.arity(),
                args.len()
            )),
            Op::Prim { prim, elem, .. }
                if *elem != Elem::Any && !matches!(prim, Prim::ArrayGet | Prim::ArraySet) =>
            {
                Err(format!("{prim:?} cannot carry an elem ({elem:?})"))
            }
            Op::Code { op, args } if !op.arity(args.len()) => {
                Err(format!("{op:?} cannot take {} arguments", args.len()))
            }
            Op::Handle {
                effect, clauses, ..
            } => {
                let e = self.effect(*effect)?;
                if clauses.len() == e.ops.len() {
                    Ok(())
                } else {
                    Err(format!(
                        "a handler of `{}` has {} clauses for {} operations",
                        e.name,
                        clauses.len(),
                        e.ops.len()
                    ))
                }
            }
            Op::Perform {
                effect,
                index,
                args,
            } => {
                let e = self.effect(*effect)?;
                let (name, n) = e
                    .ops
                    .get(*index as usize)
                    .ok_or_else(|| format!("operation {index} of `{}` is out of range", e.name))?;
                if *n as usize == args.len() {
                    Ok(())
                } else {
                    Err(format!(
                        "operation `{}.{name}` takes {n} arguments, not {}",
                        e.name,
                        args.len()
                    ))
                }
            }
            Op::Code { op, .. } => match op.code_ref() {
                Some(k) if k as usize >= self.code_refs.len() => {
                    Err(format!("code reference {k} is out of range"))
                }
                _ => Ok(()),
            },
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
            Term::SwitchTag { arms, default, .. } => {
                let mut seen = HashSet::new();
                for (c, _) in arms {
                    if (*c as usize) >= self.ctors.len() {
                        return Err(format!("constructor {c} is out of range"));
                    }
                    if !seen.insert(*c) {
                        return Err(format!("duplicate switch arm for constructor {c}"));
                    }
                }
                no_params(f, arms.iter().map(|a| a.1).chain(*default))
            }
            Term::SwitchInt { arms, default, .. } => {
                let mut seen = HashSet::new();
                for (k, _) in arms {
                    if !seen.insert(*k) {
                        return Err(format!("duplicate switch arm for key {k}"));
                    }
                }
                no_params(f, arms.iter().map(|a| a.1).chain([*default]))
            }
            _ => Ok(()),
        }
    }

    fn effect(&self, e: EffectId) -> Result<&EffectInfo, String> {
        self.effects
            .get(e as usize)
            .ok_or_else(|| format!("effect {e} is out of range"))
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

/// Switch targets take no parameters, since nothing passes them values.
fn no_params(f: &Fun, targets: impl Iterator<Item = BlockId>) -> Result<(), String> {
    for t in targets {
        if !f.blocks[t as usize].params.is_empty() {
            return Err(format!(
                "a switch targets block {t}, which takes parameters"
            ));
        }
    }
    Ok(())
}

/// The blocks reachable from block 0.
fn reachable(succ: &[Vec<BlockId>]) -> Vec<bool> {
    let mut seen = vec![false; succ.len()];
    let mut stack = vec![0usize];
    seen[0] = true;
    while let Some(b) = stack.pop() {
        for t in &succ[b] {
            if !seen[*t as usize] {
                seen[*t as usize] = true;
                stack.push(*t as usize);
            }
        }
    }
    seen
}

/// `dom[b]`: the blocks that dominate `b` (including `b`). Block 0 is the entry, and an
/// unreachable block is dominated only by itself. Unreachable predecessors are ignored.
fn dominators(succ: &[Vec<BlockId>], reach: &[bool]) -> Vec<HashSet<usize>> {
    let n = succ.len();
    let mut preds = vec![Vec::new(); n];
    for (b, s) in succ.iter().enumerate() {
        if !reach[b] {
            continue;
        }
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
        Block::new(
            params,
            stmts.into_iter().map(|(v, op)| Stmt::Let(v, op)).collect(),
            term,
        )
    }

    fn prog(blocks: Vec<Block>, vars: u32) -> Program {
        Program {
            ctors: vec![],
            prelude: vec![],
            funs: vec![Fun {
                name: "f".into(),
                def: "f".into(),
                params: vec![],
                blocks,
                vars,
                origin: None,
                binders: vec![],
                members: vec![],
            }],
            globals: vec![],
            code_refs: vec![],
            entry: 0,
            members: Default::default(),
            effects: vec![],
            applies: Default::default(),
            canon: vec![],
            ctor_canon: vec![],
            applied: Default::default(),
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
    fn rejects_a_branch_to_block_zero() {
        let mut p = diamond(2);
        p.funs[0].blocks[1].term = Term::Jump {
            target: 0,
            args: vec![],
        };
        let e = p.validate().unwrap_err();
        assert!(e.contains("entry block 0"), "{e}");
        let mut p = diamond(2);
        p.funs[0].blocks[0].term = Term::SwitchInt {
            scrut: 0,
            arms: vec![(1, 0)],
            default: 2,
        };
        assert!(p.validate().unwrap_err().contains("entry block 0"));
    }

    #[test]
    fn rejects_parameters_on_block_zero() {
        let p = prog(vec![block(vec![0], vec![], Term::Ret(0))], 1);
        let e = p.validate().unwrap_err();
        assert!(e.contains("takes parameters"), "{e}");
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

    /// P3: only a direct array-get/array-set! may carry an element type.
    #[test]
    fn rejects_an_elem_on_a_non_array_prim() {
        let p = prog(
            vec![block(
                vec![],
                vec![
                    (0, Op::Const(Const::Int(1))),
                    (
                        1,
                        Op::Prim {
                            prim: Prim::Add,
                            args: vec![0, 0],
                            elem: Elem::Bool,
                        },
                    ),
                ],
                Term::Ret(1),
            )],
            2,
        );
        let e = p.validate().unwrap_err();
        assert!(e.contains("elem"), "{e}");
    }

    /// P3: an element type on an array-get is accepted.
    #[test]
    fn accepts_an_elem_on_an_array_get() {
        let p = prog(
            vec![block(
                vec![],
                vec![
                    (0, Op::Const(Const::Int(1))),
                    (1, Op::Const(Const::Bool(true))),
                    (2, Op::prim(Prim::ArrayNew, vec![0, 1])),
                    (
                        3,
                        Op::Prim {
                            prim: Prim::ArrayGet,
                            args: vec![0, 2],
                            elem: Elem::Bool,
                        },
                    ),
                ],
                Term::Ret(3),
            )],
            4,
        );
        p.validate().unwrap_or_else(|e| panic!("{e}"));
    }

    #[test]
    fn rejects_use_before_definition_and_bad_arities() {
        let p = prog(
            vec![block(
                vec![],
                vec![
                    (0, Op::prim(Prim::Not, vec![1])),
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
                vec![(0, Op::prim(Prim::Add, vec![]))],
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
        // Block 1 is unreachable and never runs, so its uses are not checked.
        assert!(p.validate().is_ok());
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

    #[test]
    fn rejects_switch_targets_with_params() {
        let p = prog(
            vec![
                block(
                    vec![],
                    vec![(0, Op::Const(Const::Int(0)))],
                    Term::SwitchInt {
                        scrut: 0,
                        arms: vec![],
                        default: 1,
                    },
                ),
                block(vec![1], vec![], Term::Ret(1)),
            ],
            2,
        );
        let e = p.validate().unwrap_err();
        assert!(e.contains("block 1"), "{e}");
    }

    #[test]
    fn rejects_switch_targets_with_several_predecessors() {
        let p = prog(
            vec![
                block(
                    vec![],
                    vec![(0, Op::Const(Const::Int(0)))],
                    Term::SwitchInt {
                        scrut: 0,
                        arms: vec![(1, 1)],
                        default: 1,
                    },
                ),
                block(vec![], vec![], Term::Ret(0)),
            ],
            1,
        );
        let e = p.validate().unwrap_err();
        assert!(e.contains("incoming edges"), "{e}");
    }

    #[test]
    fn rejects_duplicate_switch_keys() {
        let int = |arms| {
            prog(
                vec![
                    block(
                        vec![],
                        vec![(0, Op::Const(Const::Int(0)))],
                        Term::SwitchInt {
                            scrut: 0,
                            arms,
                            default: 1,
                        },
                    ),
                    block(vec![], vec![], Term::Ret(0)),
                    block(vec![], vec![], Term::Ret(0)),
                ],
                1,
            )
        };
        assert!(int(vec![(1, 2)]).validate().is_ok());
        assert!(
            int(vec![(1, 1), (1, 1)])
                .validate()
                .unwrap_err()
                .contains("duplicate")
        );
        let mut p = int(vec![]);
        p.ctors = vec![CtorInfo {
            ty: (alang_store::Hash([0; 32]), 0),
            name: "A".into(),
            arity: 0,
        }];
        p.funs[0].blocks[0].term = Term::SwitchTag {
            scrut: 0,
            arms: vec![(0, 1), (0, 1)],
            default: None,
        };
        assert!(p.validate().unwrap_err().contains("duplicate"));
    }

    #[test]
    fn unreachable_predecessors_do_not_shrink_dominators() {
        // Block 2 is unreachable and jumps to block 1; block 1 still sees block 0's variable.
        let p = prog(
            vec![
                block(
                    vec![],
                    vec![(0, Op::Const(Const::Int(1)))],
                    Term::Jump {
                        target: 1,
                        args: vec![],
                    },
                ),
                block(vec![], vec![], Term::Ret(0)),
                block(
                    vec![],
                    vec![],
                    Term::Jump {
                        target: 1,
                        args: vec![],
                    },
                ),
            ],
            1,
        );
        p.validate().unwrap();
    }

    #[test]
    fn origins_must_cover_every_statement_and_the_terminator() {
        let mut p = prog(
            vec![Block::new(
                vec![],
                vec![Stmt::Let(0, Op::Const(Const::Int(1)))],
                Term::Ret(0),
            )],
            1,
        );
        p.funs[0].blocks[0].origins.pop();
        assert!(p.validate().unwrap_err().contains("origins"));
    }

    #[test]
    fn marks_must_be_sorted_and_in_range() {
        let mut p = prog(
            vec![Block::new(
                vec![],
                vec![Stmt::Let(0, Op::Const(Const::Int(1)))],
                Term::Ret(0),
            )],
            1,
        );
        p.funs[0].blocks[0].marks = vec![Mark {
            pc: 2,
            node: 0,
            body: false,
        }];
        assert!(p.validate().unwrap_err().contains("mark"));
        p.funs[0].blocks[0].marks = vec![
            Mark {
                pc: 1,
                node: 0,
                body: false,
            },
            Mark {
                pc: 0,
                node: 1,
                body: false,
            },
        ];
        assert!(p.validate().unwrap_err().contains("mark"));
    }

    #[test]
    fn binders_must_name_variables_in_range() {
        let mut p = prog(
            vec![Block::new(
                vec![],
                vec![Stmt::Let(0, Op::Const(Const::Int(1)))],
                Term::Ret(0),
            )],
            1,
        );
        p.funs[0].binders = vec![(
            1,
            Binder {
                node: 0,
                arm: 0,
                index: 0,
            },
        )];
        assert!(p.validate().unwrap_err().contains("binder"));
    }

    #[test]
    fn letrec_members_must_name_variables_and_closure_functions_in_range() {
        let mut p = prog(
            vec![Block::new(
                vec![],
                vec![Stmt::Let(0, Op::Const(Const::Int(1)))],
                Term::Ret(0),
            )],
            1,
        );
        let site = Binder {
            node: 0,
            arm: 0,
            index: 0,
        };
        p.funs[0].members = vec![(1, site, 0)];
        assert!(p.validate().unwrap_err().contains("member variable"));
        p.funs[0].members = vec![(0, site, 9)];
        assert!(p.validate().unwrap_err().contains("out of range"));
        // Function 0 takes no arguments, not a closure's two.
        p.funs[0].members = vec![(0, site, 0)];
        assert!(p.validate().unwrap_err().contains("takes 0 arguments"));
    }
}

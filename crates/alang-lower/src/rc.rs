//! Reference-counting insertion: the ownership contract in `ir.rs`, applied by liveness.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ir::*;

type Set = BTreeSet<Var>;

/// Inserts `inc`/`dec` into every function of `p`.
pub fn insert(p: &mut Program) {
    for f in &mut p.funs {
        insert_fun(f);
    }
}

/// The variables an operation consumes, with repetition.
fn consumed(op: &Op) -> Vec<Var> {
    match op {
        Op::Alloc { fields: xs, .. }
        | Op::Call { args: xs, .. }
        | Op::MakeClosure { captured: xs, .. }
        | Op::Perform { args: xs, .. } => xs.clone(),
        Op::CallClosure { clo, arg } => vec![*clo, *arg],
        Op::Handle {
            body, clauses, ret, ..
        } => std::iter::once(*body)
            .chain(clauses.iter().copied())
            .chain(*ret)
            .collect(),
        Op::Const(_) | Op::Field { .. } | Op::Global(_) | Op::Prim { .. } | Op::Code { .. } => {
            vec![]
        }
    }
}

/// The variables an operation borrows, without repetition.
fn borrowed(op: &Op) -> Set {
    match op {
        Op::Field { obj, .. } => [*obj].into(),
        Op::Prim { args, .. } | Op::Code { args, .. } => args.iter().copied().collect(),
        _ => Set::new(),
    }
}

fn count(vs: &[Var]) -> Vec<(Var, usize)> {
    let mut out: Vec<(Var, usize)> = Vec::new();
    for v in vs {
        match out.iter_mut().find(|(u, _)| u == v) {
            Some((_, c)) => *c += 1,
            None => out.push((*v, 1)),
        }
    }
    out
}

/// The variables needed at a terminator, before it runs.
fn live_at_term(t: &Term, live_in: &[Set]) -> Set {
    match t {
        Term::Ret(x) => [*x].into(),
        Term::TailCall { args, .. } => args.iter().copied().collect(),
        Term::TailCallClosure { clo, arg } => [*clo, *arg].into(),
        Term::Jump { target, args } => {
            let mut s = live_in[*target as usize].clone();
            s.extend(args.iter().copied());
            s
        }
        Term::SwitchTag { scrut, .. } | Term::SwitchInt { scrut, .. } => {
            let mut s: Set = t
                .successors()
                .iter()
                .flat_map(|b| live_in[*b as usize].iter().copied())
                .collect();
            s.insert(*scrut);
            s
        }
        Term::Unreachable => Set::new(),
    }
}

/// The references a frame of `f` owns while paused inside statement `pc - 1` of `block`
/// (spec §6.3), one entry per reference: what unwinding must dec. Statements before `pc - 1`
/// ran fully. The paused one (a call, or a primitive that faulted or was cancelled) has
/// consumed its consuming uses but not defined its result. `live` is `liveness(f)` of the
/// final, reference-counted IR. This describes a frame paused *inside* statement `pc - 1`
/// (`pc == stmts.len()` still means inside the last statement), never one stopped between
/// statements.
pub fn owned_at(f: &Fun, live: &[Set], block: BlockId, pc: usize) -> Vec<Var> {
    owned(f, live, block, pc, false)
}

/// The references a frame of `f` owns when stopped *between* statements of `block`: statements
/// before `pc` ran fully and statement `pc` (or the terminator, at `stmts.len()`) has not
/// started. Compare [`owned_at`], for a frame paused inside statement `pc - 1`.
pub fn owned_between(f: &Fun, live: &[Set], block: BlockId, pc: usize) -> Vec<Var> {
    owned(f, live, block, pc, true)
}

/// `finished`: whether statement `pc - 1` defined its result.
fn owned(f: &Fun, live: &[Set], block: BlockId, pc: usize, finished: bool) -> Vec<Var> {
    let b = &f.blocks[block as usize];
    let mut n: BTreeMap<Var, u32> = BTreeMap::new();
    let entry_params: &[Var] = if block == 0 { &f.params } else { &[] };
    for v in live[block as usize]
        .iter()
        .chain(&b.params)
        .chain(entry_params)
    {
        n.insert(*v, 1);
    }
    fn take(n: &mut BTreeMap<Var, u32>, v: Var) {
        let c = n.get_mut(&v);
        debug_assert!(c.is_some(), "v{v} is consumed but not owned");
        if let Some(c) = c {
            *c -= 1;
            if *c == 0 {
                n.remove(&v);
            }
        }
    }
    for (i, st) in b.stmts[..pc].iter().enumerate() {
        match st {
            Stmt::Inc(v) => *n.entry(*v).or_default() += 1,
            Stmt::Dec(v) => take(&mut n, *v),
            Stmt::Let(d, op) => {
                for c in consumed(op) {
                    take(&mut n, c);
                }
                if finished || i + 1 < pc {
                    *n.entry(*d).or_default() += 1;
                }
            }
        }
    }
    n.into_iter()
        .flat_map(|(v, c)| std::iter::repeat_n(v, c as usize))
        .collect()
}

/// `live_in[b]`: the variables used in or after `b` before being redefined (not `b`'s params).
pub fn liveness(f: &Fun) -> Vec<Set> {
    let mut live_in = vec![Set::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (i, b) in f.blocks.iter().enumerate().rev() {
            let mut s = live_at_term(&b.term, &live_in);
            for st in b.stmts.iter().rev() {
                if let Some(v) = st.def() {
                    s.remove(&v);
                }
                s.extend(st.uses());
            }
            for p in &b.params {
                s.remove(p);
            }
            if s != live_in[i] {
                live_in[i] = s;
                changed = true;
            }
        }
        if !changed {
            return live_in;
        }
    }
}

/// Incs needed before a terminator so that each consumer gets its own reference.
fn term_incs(t: &Term, live_in: &[Set]) -> Vec<Var> {
    let mut out = Vec::new();
    match t {
        Term::TailCall { args, .. } => {
            for (v, c) in count(args) {
                out.extend(std::iter::repeat_n(v, c - 1));
            }
        }
        Term::TailCallClosure { clo, arg } if clo == arg => out.push(*clo),
        Term::Jump { target, args } => {
            for (v, c) in count(args) {
                let through = usize::from(live_in[*target as usize].contains(&v));
                out.extend(std::iter::repeat_n(v, c - 1 + through));
            }
        }
        _ => {}
    }
    out
}

pub(crate) fn insert_fun(f: &mut Fun) {
    let live_in = liveness(f);
    // Switch targets have one predecessor (validated), so their entry decs are unambiguous.
    let mut entry_decs: HashMap<usize, Set> = HashMap::new();
    for b in &f.blocks {
        if matches!(b.term, Term::SwitchTag { .. } | Term::SwitchInt { .. }) {
            let at = live_at_term(&b.term, &live_in);
            for s in b.term.successors() {
                let d: Set = at.difference(&live_in[s as usize]).copied().collect();
                entry_decs.entry(s as usize).or_default().extend(d);
            }
        }
    }
    let fun_params = f.params.clone();
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        let n = b.stmts.len();
        debug_assert_eq!(
            b.origins.len(),
            n + 1,
            "a block's origins cover its statements"
        );
        let mut l = live_at_term(&b.term, &live_in);
        let term_incs: Vec<Stmt> = term_incs(&b.term, &live_in)
            .into_iter()
            .map(Stmt::Inc)
            .collect();
        // Each original statement's group: the incs before it, it, the decs after it.
        let mut groups: Vec<Vec<Stmt>> = vec![Vec::new(); n];
        for (i, st) in b.stmts.iter().enumerate().rev() {
            let Stmt::Let(v, op) = st else {
                panic!("rc::insert runs once, on statements without inc/dec");
            };
            debug_assert!(
                consumed(op).iter().all(|c| !borrowed(op).contains(c)),
                "an op both borrows and consumes a variable"
            );
            // Built backwards, reversed at the end.
            let mut rev = Vec::new();
            if !l.contains(v) {
                rev.push(Stmt::Dec(*v));
            }
            for u in borrowed(op).iter().rev() {
                if !l.contains(u) {
                    rev.push(Stmt::Dec(*u));
                }
            }
            l.remove(v);
            rev.push(st.clone());
            for (u, c) in count(&consumed(op)) {
                let extra = c - 1 + usize::from(l.contains(&u));
                rev.extend(std::iter::repeat_n(Stmt::Inc(u), extra));
            }
            l.extend(op.uses());
            rev.reverse();
            groups[i] = rev;
        }
        let mut stmts: Vec<Stmt> = entry_decs
            .get(&bi)
            .into_iter()
            .flatten()
            .map(|v| Stmt::Dec(*v))
            .collect();
        let params = b.params.iter().chain(if bi == 0 {
            fun_params.iter()
        } else {
            [].iter()
        });
        for p in params {
            if !l.contains(p) {
                stmts.push(Stmt::Dec(*p));
            }
        }
        // Block-entry decs serve no statement.
        let mut origins = vec![NO_NODE; stmts.len()];
        // Where original statement `i`'s group starts (`at[n]`: the terminator's incs).
        let mut at: Vec<u32> = Vec::with_capacity(n + 1);
        for (i, g) in groups.into_iter().enumerate() {
            at.push(stmts.len() as u32);
            origins.extend(std::iter::repeat_n(b.origins[i], g.len()));
            stmts.extend(g);
        }
        at.push(stmts.len() as u32);
        origins.extend(std::iter::repeat_n(b.origins[n], term_incs.len() + 1));
        stmts.extend(term_incs);
        for m in &mut b.marks {
            m.pc = at[m.pc as usize];
        }
        b.stmts = stmts;
        b.origins = origins;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fun(params: Vec<Var>, blocks: Vec<Block>, vars: u32) -> Fun {
        Fun {
            name: "f".into(),
            def: "f".into(),
            params,
            blocks,
            vars,
            origin: None,
            binders: vec![],
            members: vec![],
        }
    }

    fn block(params: Vec<Var>, stmts: Vec<Stmt>, term: Term) -> Block {
        Block::new(params, stmts, term)
    }

    fn after(mut f: Fun) -> Vec<Vec<Stmt>> {
        insert_fun(&mut f);
        f.blocks.into_iter().map(|b| b.stmts).collect()
    }

    fn str_const(v: Var) -> Stmt {
        Stmt::Let(v, Op::Const(Const::Str("s".into())))
    }

    #[test]
    fn unused_parameters_are_dropped_at_entry() {
        let f = fun(
            vec![0],
            vec![block(
                vec![],
                vec![Stmt::Let(1, Op::Const(Const::Int(1)))],
                Term::Ret(1),
            )],
            2,
        );
        assert_eq!(
            after(f)[0],
            [Stmt::Dec(0), Stmt::Let(1, Op::Const(Const::Int(1)))]
        );
    }

    #[test]
    fn borrowed_values_are_dropped_after_their_last_use() {
        let len = Stmt::Let(
            1,
            Op::Prim {
                prim: Prim::StringLength,
                args: vec![0],
            },
        );
        let f = fun(
            vec![0],
            vec![block(vec![], vec![len.clone()], Term::Ret(1))],
            2,
        );
        assert_eq!(after(f)[0], [len, Stmt::Dec(0)]);
    }

    #[test]
    fn consumed_values_still_needed_are_incremented() {
        let pair = Stmt::Let(
            1,
            Op::Alloc {
                ctor: 0,
                fields: vec![0, 0],
            },
        );
        let len = Stmt::Let(
            2,
            Op::Prim {
                prim: Prim::StringLength,
                args: vec![0],
            },
        );
        let f = fun(
            vec![0],
            vec![block(vec![], vec![pair.clone(), len.clone()], Term::Ret(1))],
            3,
        );
        // `0` is consumed twice by the Alloc and then borrowed by the Prim: two incs before the
        // Alloc. The Prim is its last use, so a dec follows it. The Prim's result `2` is dead.
        assert_eq!(
            after(f)[0],
            [
                Stmt::Inc(0),
                Stmt::Inc(0),
                pair,
                len,
                Stmt::Dec(0),
                Stmt::Dec(2)
            ]
        );
    }

    #[test]
    fn dead_results_are_dropped() {
        let call = Stmt::Let(
            1,
            Op::Call {
                fun: 0,
                args: vec![],
            },
        );
        let f = fun(
            vec![0],
            vec![block(vec![], vec![call.clone()], Term::Ret(0))],
            2,
        );
        assert_eq!(after(f)[0], [call, Stmt::Dec(1)]);
    }

    #[test]
    fn switch_targets_drop_what_they_do_not_need() {
        // b0: switch-int p {1 → b1} default b2;  b1: ret q;  b2: c = 7; ret c
        let c = Stmt::Let(2, Op::Const(Const::Int(7)));
        let f = fun(
            vec![0, 1],
            vec![
                block(
                    vec![],
                    vec![],
                    Term::SwitchInt {
                        scrut: 0,
                        arms: vec![(1, 1)],
                        default: 2,
                    },
                ),
                block(vec![], vec![], Term::Ret(1)),
                block(vec![], vec![c.clone()], Term::Ret(2)),
            ],
            3,
        );
        let b = after(f);
        assert_eq!(b[0], []);
        assert_eq!(b[1], [Stmt::Dec(0)]);
        assert_eq!(b[2], [Stmt::Dec(0), Stmt::Dec(1), c]);
    }

    #[test]
    fn jumps_pass_ownership_and_live_through_values_get_an_extra_reference() {
        // b0: x = "s"; jump b1 [x];  b1(y): z = Alloc [y, x]; ret z
        let alloc = Stmt::Let(
            2,
            Op::Alloc {
                ctor: 0,
                fields: vec![1, 0],
            },
        );
        let f = fun(
            vec![],
            vec![
                block(
                    vec![],
                    vec![str_const(0)],
                    Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                ),
                block(vec![1], vec![alloc.clone()], Term::Ret(2)),
            ],
            3,
        );
        let b = after(f);
        assert_eq!(b[0], [str_const(0), Stmt::Inc(0)]);
        assert_eq!(b[1], [alloc]);
    }

    #[test]
    fn tail_calls_with_repeated_arguments() {
        let f = fun(
            vec![0],
            vec![block(
                vec![],
                vec![],
                Term::TailCall {
                    fun: 0,
                    args: vec![0, 0],
                },
            )],
            1,
        );
        assert_eq!(after(f)[0], [Stmt::Inc(0)]);
    }

    #[test]
    fn owned_at_counts_references_up_to_the_paused_statement() {
        // f(x0) = let v1 = string-length x0 in let v2 = f(x0, x0) in v2
        let mut f = fun(
            vec![0],
            vec![block(
                vec![],
                vec![
                    Stmt::Let(
                        1,
                        Op::Prim {
                            prim: Prim::StringLength,
                            args: vec![0],
                        },
                    ),
                    Stmt::Let(
                        2,
                        Op::Call {
                            fun: 0,
                            args: vec![0, 0],
                        },
                    ),
                ],
                Term::Ret(2),
            )],
            3,
        );
        insert_fun(&mut f);
        let call = Stmt::Let(
            2,
            Op::Call {
                fun: 0,
                args: vec![0, 0],
            },
        );
        assert_eq!(f.blocks[0].stmts[1..], [Stmt::Dec(1), Stmt::Inc(0), call]);
        let live = liveness(&f);
        // Faulting in `string-length`: x0 is still owned, v1 isn't defined.
        assert_eq!(owned_at(&f, &live, 0, 1), [0]);
        // Just after the inc: two references to x0.
        assert_eq!(owned_at(&f, &live, 0, 3), [0, 0]);
        // Paused in the call: both references went to the callee.
        assert_eq!(owned_at(&f, &live, 0, 4), Vec::<Var>::new());
    }

    #[test]
    fn rc_insertion_keeps_origins_and_moves_marks_with_their_statement() {
        // b0: v1 = alloc[v0, v0] (node 7, mark at pc 0 for node 7); v2 = string-length v0 (node 8,
        // mark at pc 1 for node 8); ret v1 (node 9, mark at pc 2 for node 9).
        let pair = Stmt::Let(
            1,
            Op::Alloc {
                ctor: 0,
                fields: vec![0, 0],
            },
        );
        let len = Stmt::Let(
            2,
            Op::Prim {
                prim: Prim::StringLength,
                args: vec![0],
            },
        );
        let mut b = block(vec![], vec![pair.clone(), len.clone()], Term::Ret(1));
        b.origins = vec![7, 8, 9];
        b.marks = vec![
            Mark {
                pc: 0,
                node: 7,
                body: true,
            },
            Mark {
                pc: 1,
                node: 8,
                body: false,
            },
            Mark {
                pc: 2,
                node: 9,
                body: false,
            },
        ];
        let mut f = fun(vec![0], vec![b], 3);
        insert_fun(&mut f);
        let b = &f.blocks[0];
        // [inc v0, inc v0, pair, len, dec v0, dec v2] (see consumed_values_still_needed_are_incremented)
        assert_eq!(b.origins, [7, 7, 7, 8, 8, 8, 9]);
        assert_eq!(
            b.marks,
            [
                Mark {
                    pc: 0,
                    node: 7,
                    body: true
                },
                Mark {
                    pc: 3,
                    node: 8,
                    body: false
                },
                Mark {
                    pc: 6,
                    node: 9,
                    body: false
                },
            ]
        );
    }

    #[test]
    fn block_entry_decs_have_no_origin_and_marks_follow_them() {
        let c = Stmt::Let(2, Op::Const(Const::Int(7)));
        let mut b2 = block(vec![], vec![c.clone()], Term::Ret(2));
        b2.origins = vec![5, 6];
        b2.marks = vec![Mark {
            pc: 0,
            node: 5,
            body: false,
        }];
        let mut f = fun(
            vec![0, 1],
            vec![
                block(
                    vec![],
                    vec![],
                    Term::SwitchInt {
                        scrut: 0,
                        arms: vec![(1, 1)],
                        default: 2,
                    },
                ),
                block(vec![], vec![], Term::Ret(1)),
                b2,
            ],
            3,
        );
        insert_fun(&mut f);
        assert_eq!(f.blocks[2].stmts, [Stmt::Dec(0), Stmt::Dec(1), c]);
        assert_eq!(f.blocks[2].origins, [NO_NODE, NO_NODE, 5, 6]);
        assert_eq!(
            f.blocks[2].marks,
            [Mark {
                pc: 2,
                node: 5,
                body: false
            }]
        );
    }

    #[test]
    fn owned_between_counts_a_statement_that_finished() {
        // Same function as owned_at_counts_references_up_to_the_paused_statement.
        let mut f = fun(
            vec![0],
            vec![block(
                vec![],
                vec![
                    Stmt::Let(
                        1,
                        Op::Prim {
                            prim: Prim::StringLength,
                            args: vec![0],
                        },
                    ),
                    Stmt::Let(
                        2,
                        Op::Call {
                            fun: 0,
                            args: vec![0, 0],
                        },
                    ),
                ],
                Term::Ret(2),
            )],
            3,
        );
        insert_fun(&mut f);
        let live = liveness(&f);
        // Before statement 1 (the dec of v1): v0 and v1 are both owned.
        assert_eq!(owned_between(&f, &live, 0, 1), [0, 1]);
        // Before the call (statement 3, after `dec v1; inc v0`): both references to v0.
        assert_eq!(owned_between(&f, &live, 0, 3), [0, 0]);
    }
}

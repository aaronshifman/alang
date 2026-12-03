//! Totality (spec §4, plan A10). Before inference, decides which references to a recursive
//! group's members may not terminate; inference adds `div` at exactly those references.
//!
//! A reference is structural only if all of these hold:
//! - it is the head of a call with at least the member's arity of arguments;
//! - it is not under a nested `fn`, `quote` or `splice` inside the member's own top-level lambda;
//! - the group has one parameter position per member such that every such call passes, at the
//!   callee's position, a strict subterm of the caller's parameter at the caller's position.
//!
//! A strict subterm is a variable bound inside a constructor pattern of a `match` on that
//! parameter (or on another strict subterm of it), or a `let` alias of one.

use std::collections::{BTreeSet, HashMap, HashSet};

use alang_syntax::{AstPath, DefDecl, Expr, LetRec, Pattern};

use crate::program::{free_globals, sccs};

/// The most assignments of decreasing positions the search tries per group.
const MAX_STEPS: usize = 10_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Local {
    /// The member's own k-th parameter.
    Param(usize),
    /// A strict subterm of parameter k.
    Sub(usize),
    Other,
}

struct Call {
    caller: usize,
    callee: usize,
    /// For each of the callee's parameters: `Some(k)` when the argument is a strict subterm of
    /// the caller's parameter k.
    args: Vec<Option<usize>>,
    /// Where the callee's name is (the call's `head`).
    path: String,
}

struct Walk<'a> {
    /// Group members by name: (index in the group, arity).
    members: &'a HashMap<&'a str, (usize, usize)>,
    caller: usize,
    scope: Vec<(String, Local)>,
    /// How many `fn`, `quote` or `splice` forms enclose the current expression.
    nested: u32,
    calls: Vec<Call>,
    /// References that are never structural.
    sites: Vec<String>,
}

impl Walk<'_> {
    fn local(&self, n: &str) -> Option<Local> {
        self.scope
            .iter()
            .rev()
            .find(|(m, _)| m == n)
            .map(|(_, l)| *l)
    }

    fn member(&self, n: &str) -> Option<(usize, usize)> {
        match self.local(n) {
            Some(_) => None,
            None => self.members.get(n).copied(),
        }
    }

    fn subterm(&self, e: &Expr) -> Option<usize> {
        match e {
            Expr::Var(n) => match self.local(n) {
                Some(Local::Sub(k)) => Some(k),
                _ => None,
            },
            _ => None,
        }
    }

    fn expr(&mut self, e: &Expr, path: &AstPath) {
        match e {
            Expr::Lit(_) | Expr::Hole(_) => {}
            Expr::Var(n) => {
                if self.member(n).is_some() {
                    self.sites.push(path.to_string());
                }
            }
            Expr::App(f, args) => {
                let call = match &**f {
                    Expr::Var(n) => self.member(n),
                    _ => None,
                }
                .filter(|(_, arity)| self.nested == 0 && *arity > 0 && args.len().max(1) >= *arity);
                match call {
                    Some((callee, arity)) => {
                        let args = (0..arity)
                            .map(|i| args.get(i).and_then(|a| self.subterm(a)))
                            .collect();
                        self.calls.push(Call {
                            caller: self.caller,
                            callee,
                            args,
                            path: path.head().to_string(),
                        });
                    }
                    None => self.expr(f, &path.head()),
                }
                for (i, a) in args.iter().enumerate() {
                    self.expr(a, &path.arg(i));
                }
            }
            Expr::Ctor(_, args) => {
                for (i, a) in args.iter().enumerate() {
                    self.expr(a, &path.arg(i));
                }
            }
            Expr::Fn(params, body) => {
                let mark = self.scope.len();
                self.scope
                    .extend(params.iter().map(|p| (p.clone(), Local::Other)));
                self.nested += 1;
                self.expr(body, &path.fn_body());
                self.nested -= 1;
                self.scope.truncate(mark);
            }
            Expr::Let(binds, body) => {
                let mark = self.scope.len();
                for (i, (n, v)) in binds.iter().enumerate() {
                    self.expr(v, &path.bind(i));
                    let l = self.subterm(v).map_or(Local::Other, Local::Sub);
                    self.scope.push((n.clone(), l));
                }
                self.expr(body, &path.let_body());
                self.scope.truncate(mark);
            }
            Expr::If(c, t, el) => {
                self.expr(c, &path.cond());
                self.expr(t, &path.then_branch());
                self.expr(el, &path.else_branch());
            }
            Expr::Match(s, arms) => {
                self.expr(s, &path.scrutinee());
                let root = match &**s {
                    Expr::Var(n) => self.local(n),
                    _ => None,
                };
                for (i, arm) in arms.iter().enumerate() {
                    let mark = self.scope.len();
                    self.bind(&arm.pat, root, 0);
                    self.expr(&arm.rhs, &path.arm(i).rhs());
                    self.scope.truncate(mark);
                }
            }
            Expr::The(_, inner) => self.expr(inner, &path.expr()),
            Expr::Quote(inner) => {
                self.nested += 1;
                self.expr(inner, &path.quoted());
                self.nested -= 1;
            }
            Expr::Splice(inner) => {
                self.nested += 1;
                self.expr(inner, &path.spliced());
                self.nested -= 1;
            }
            // The handled body runs where the `handle` is; clause bodies and the return clause
            // are lambda bodies (H6, H17).
            Expr::Handle(h) => {
                self.expr(&h.body, &path.handled());
                for (i, c) in h.clauses.iter().enumerate() {
                    let mark = self.scope.len();
                    self.scope.extend(
                        c.params
                            .iter()
                            .chain(std::iter::once(&c.resume))
                            .map(|p| (p.clone(), Local::Other)),
                    );
                    self.nested += 1;
                    self.expr(&c.body, &path.clause(i).clause_body());
                    self.nested -= 1;
                    self.scope.truncate(mark);
                }
                if let Some(r) = &h.ret {
                    let mark = self.scope.len();
                    self.scope.push((r.param.clone(), Local::Other));
                    self.nested += 1;
                    self.expr(&r.body, &path.ret().clause_body());
                    self.nested -= 1;
                    self.scope.truncate(mark);
                }
            }
            // The group's names shadow outer members; each value is a `fn`, so its body is
            // nested. The group's own analysis is `letrec_div_sites`, run by inference.
            Expr::LetRec(lr) => {
                let mark = self.scope.len();
                self.scope
                    .extend(lr.binds.iter().map(|b| (b.name.clone(), Local::Other)));
                for (i, b) in lr.binds.iter().enumerate() {
                    self.expr(&b.value, &path.bind(i));
                }
                self.expr(&lr.body, &path.let_body());
                self.scope.truncate(mark);
            }
        }
    }

    /// Binds a pattern's variables. Under a constructor (`depth > 0`) of a match on a parameter
    /// or subterm, they are strict subterms; a whole-scrutinee variable aliases a subterm only.
    fn bind(&mut self, p: &Pattern, root: Option<Local>, depth: usize) {
        match p {
            Pattern::Var(n) => {
                let l = match (root, depth) {
                    (Some(Local::Param(k) | Local::Sub(k)), d) if d > 0 => Local::Sub(k),
                    (Some(Local::Sub(k)), 0) => Local::Sub(k),
                    _ => Local::Other,
                };
                self.scope.push((n.clone(), l));
            }
            Pattern::Ctor(_, ps) => ps.iter().for_each(|q| self.bind(q, root, depth + 1)),
            Pattern::Wild | Pattern::Lit(_) => {}
        }
    }
}

/// Whether some choice of one parameter position per member makes every call decrease.
fn decreasing(arities: &[usize], calls: &[Call]) -> bool {
    fn go(
        i: usize,
        arities: &[usize],
        calls: &[Call],
        pos: &mut Vec<Option<usize>>,
        steps: &mut usize,
    ) -> bool {
        if i == arities.len() {
            return true;
        }
        for k in 0..arities[i] {
            *steps += 1;
            if *steps > MAX_STEPS {
                return false;
            }
            pos[i] = Some(k);
            let consistent = calls.iter().all(|c| match (pos[c.caller], pos[c.callee]) {
                (Some(pc), Some(pe)) => c.args[pe] == Some(pc),
                _ => true,
            });
            if consistent && go(i + 1, arities, calls, pos, steps) {
                return true;
            }
        }
        pos[i] = None;
        false
    }
    go(0, arities, calls, &mut vec![None; arities.len()], &mut 0)
}

/// One member of a recursive group: its name, its parameters, its arity (0 when it is not a
/// lambda), its body (inside the lambda, if any) and the body's path.
struct GroupFn<'a> {
    name: &'a str,
    params: &'a [String],
    arity: usize,
    body: &'a Expr,
    body_path: AstPath,
}

/// The paths (as text) of every reference, in `defs`' recursive groups, that may diverge.
pub(crate) fn div_sites(defs: &[&DefDecl]) -> HashSet<String> {
    let members: Vec<GroupFn<'_>> = defs
        .iter()
        .map(|d| {
            let mut path = AstPath::root(d.name.clone()).body();
            let mut body = &d.body;
            while let Expr::The(_, inner) = body {
                path = path.expr();
                body = inner;
            }
            match body {
                Expr::Fn(ps, b) => GroupFn {
                    name: &d.name,
                    params: ps,
                    arity: ps.len().max(1),
                    body: b,
                    body_path: path.fn_body(),
                },
                other => GroupFn {
                    name: &d.name,
                    params: &[],
                    arity: 0,
                    body: other,
                    body_path: path,
                },
            }
        })
        .collect();
    group_sites(&members)
}

/// `group_sites` for one `letrec` at `path` (LR1): its members are `fn`s at `bind[i]`.
pub(crate) fn letrec_div_sites(lr: &LetRec, path: &AstPath) -> HashSet<String> {
    let members: Vec<GroupFn<'_>> = lr
        .binds
        .iter()
        .enumerate()
        .map(|(i, b)| match &b.value {
            Expr::Fn(ps, body) => GroupFn {
                name: &b.name,
                params: ps,
                arity: ps.len().max(1),
                body,
                body_path: path.bind(i).fn_body(),
            },
            // The parser makes every letrec value a `fn`. Were one not, it would be a member of
            // arity 0, as a top-level non-lambda is: every reference to it may diverge.
            other => {
                debug_assert!(false, "a letrec value that is not a fn: {other:?}");
                GroupFn {
                    name: &b.name,
                    params: &[],
                    arity: 0,
                    body: other,
                    body_path: path.bind(i),
                }
            }
        })
        .collect();
    group_sites(&members)
}

/// The paths (as text) of the references among `members` that may recurse forever: in each
/// recursive component, every reference that is not a call under no lambda, plus every call when
/// no choice of decreasing parameter positions covers them all.
fn group_sites(members: &[GroupFn<'_>]) -> HashSet<String> {
    let names: Vec<&str> = members.iter().map(|m| m.name).collect();
    let deps: Vec<Vec<usize>> = members
        .iter()
        .map(|m| {
            let mut out = BTreeSet::new();
            free_globals(m.body, &mut m.params.to_vec(), &mut out);
            out.iter()
                .filter_map(|n| names.iter().position(|m| m == n))
                .collect()
        })
        .collect();
    let mut out = HashSet::new();
    for scc in sccs(&deps) {
        let recursive = scc.len() > 1 || deps[scc[0]].contains(&scc[0]);
        if !recursive {
            continue;
        }
        let group: HashMap<&str, (usize, usize)> = scc
            .iter()
            .enumerate()
            .map(|(j, &i)| (names[i], (j, members[i].arity)))
            .collect();
        let mut calls = Vec::new();
        for (j, &i) in scc.iter().enumerate() {
            let m = &members[i];
            let mut w = Walk {
                members: &group,
                caller: j,
                scope: m
                    .params
                    .iter()
                    .enumerate()
                    .map(|(k, p)| (p.clone(), Local::Param(k)))
                    .collect(),
                nested: 0,
                calls: Vec::new(),
                sites: Vec::new(),
            };
            w.expr(m.body, &m.body_path);
            out.extend(w.sites);
            calls.extend(w.calls);
        }
        let arities: Vec<usize> = scc.iter().map(|&i| members[i].arity).collect();
        if !decreasing(&arities, &calls) {
            out.extend(calls.into_iter().map(|c| c.path));
        }
    }
    out
}

/// The paths (as text) of the `fn`s on the result spine of the expression `e` at `path`: the
/// lambdas whose bodies are what applying the definition runs, reached through `the`, `fn`,
/// `let` and `letrec` bodies, and branches. A `letrec` group's `div` that a reference inside
/// any other lambda could hide (an argument to an assumed-total callee) is owned by the
/// innermost of these around it (LR1).
pub(crate) fn spine_fns(e: &Expr, path: &AstPath) -> HashSet<String> {
    fn go(e: &Expr, path: AstPath, out: &mut HashSet<String>) {
        match e {
            Expr::The(_, inner) => go(inner, path.expr(), out),
            Expr::Fn(_, body) => {
                let body_path = path.fn_body();
                out.insert(path.to_string());
                go(body, body_path, out);
            }
            Expr::Let(_, body) => go(body, path.let_body(), out),
            Expr::LetRec(lr) => go(&lr.body, path.let_body(), out),
            Expr::If(_, t, el) => {
                go(t, path.then_branch(), out);
                go(el, path.else_branch(), out);
            }
            Expr::Match(_, arms) => {
                for (i, a) in arms.iter().enumerate() {
                    go(&a.rhs, path.arm(i).rhs(), out);
                }
            }
            _ => {}
        }
    }
    let mut out = HashSet::new();
    go(e, path.clone(), &mut out);
    out
}

//! V5.1 P-1: mono's known function values. A call whose callee takes a function argument that
//! is known statically (a definition, a whitelisted builtin, a lambda literal with its captures,
//! or a function parameter of a specialised copy) calls the callee's copy specialised for it.

use std::collections::BTreeSet;

use super::*;

/// A known function value in scope (V5.1 P-1): its key, its signature, and for a lambda the
/// scope positions (absolute, bottom = 0) of the values it captured, passed first.
#[derive(Debug, Clone)]
pub(super) struct FnVal {
    pub(super) key: FnKey,
    pub(super) params: Vec<MTy>,
    pub(super) ret: MTy,
    pub(super) captures: Vec<usize>,
    /// The specialisation depth it carries (D1): 0 for named functions and builtins.
    pub(super) depth: u32,
}

/// The first `n` parameter types of function type `h` and the rest (its result), or None when
/// it has fewer than `n` (V5.1 P-1).
fn peel(h: &HTy, n: usize) -> Option<(Vec<&HTy>, &HTy)> {
    let mut ps = Vec::with_capacity(n);
    let mut t = h;
    while ps.len() < n {
        let HTy::Fun(p, _, r) = t else { return None };
        ps.push(&**p);
        t = r;
    }
    Some((ps, t))
}

/// Whether a row on function type `t`'s spine has `div` (V5.1 P-1 with LR1): a function
/// passed for a parameter of that type has its own `div` absorbed there. Closed labels only:
/// a `div` the argument adds to an open tail still shows on the callee's result.
/// Defence in depth since fix/assume-total-args, where an argument's `div` reaches the caller
/// ([`Body::div_absorbed`]).
fn spine_has_div(t: &HTy) -> bool {
    let mut t = t;
    while let HTy::Fun(_, row, r) = t {
        if let HTy::Row(ls, _, _) = &**row
            && ls.iter().any(|l| l == "div")
        {
            return true;
        }
        t = r;
    }
    false
}

/// The number of leading `Fun`s of a function type: the arity a known function passed for it
/// must have (V5.1 P-1).
fn fun_arity(t: &HTy) -> usize {
    let mut n = 0;
    let mut t = t;
    while let HTy::Fun(_, _, r) = t {
        n += 1;
        t = r;
    }
    n
}

/// V5.1 P-1: the scope a lifted lambda's body starts in, as long as `scope`: each position in
/// `keep` holds its entry (a value, known function or subject alias), every other one
/// [`Entry::Hole`]. Also the captured values' types, in position order: the lifted
/// instance's leading parameters.
fn synthetic_scope(scope: &[Entry], keep: &[bool]) -> (Vec<Entry>, Vec<MTy>) {
    let mut syn = Vec::with_capacity(scope.len());
    let mut caps = Vec::new();
    for (e, &k) in scope.iter().zip(keep) {
        if !k {
            syn.push(Entry::Hole);
            continue;
        }
        // An opaque input (V5.1 item 2) is passed as its representation and keeps its entry,
        // so the body's uses of it apply its generate-via.
        if let Some(t) = value_ty(e) {
            caps.push(t.clone());
        }
        syn.push(e.clone());
    }
    (syn, caps)
}

impl<'a, 'p> Mono<'a, 'p> {
    /// V5.1 P-1: which positions of `scope` lambda `lam` (met there) captures: its free
    /// variables, closed over the captures of each known function among them; `who` names the
    /// body in reasons.
    fn captured(&self, lam: &HCore, scope: &[Entry], who: &str) -> R<Vec<bool>> {
        let mut free = BTreeSet::new();
        free_vars(lam, 0, &mut free);
        let mut keep = vec![false; scope.len()];
        let mut todo = Vec::with_capacity(free.len());
        for i in free {
            let pos = scope
                .len()
                .checked_sub(1 + i as usize)
                .ok_or_else(|| cannot_follow(who))?;
            todo.push(pos);
        }
        while let Some(p) = todo.pop() {
            if std::mem::replace(&mut keep[p], true) {
                continue;
            }
            match &scope[p] {
                Entry::Fn(fv) => todo.extend(&fv.captures),
                // A hole is a position the enclosing lifted lambda did not capture, so nothing
                // free in its body refers to it, and a known function's captures are values it
                // kept. A lambda nested in it sees only those positions and its own binders.
                Entry::Hole => {
                    debug_assert!(false, "a lambda in {who} refers to a hole");
                    return Err(no(format!("internal: a lambda in {who} refers to a hole")));
                }
                // A call of a `letrec` member (LR1) passes its group's captures.
                Entry::Rec { group, .. } => todo.extend(&self.groups[*group].caps),
                // A value no member of an enclosing `letrec` uses (LR1) is free in none of them.
                Entry::Hidden => return Err(cannot_follow(who)),
                Entry::Val(_) | Entry::Via { .. } | Entry::Alias(..) => {}
            }
        }
        Ok(keep)
    }

    /// V5.1 P-1: the known function `fv` applied to `args` (exactly its arity); `node` is the
    /// call.
    pub(super) fn call_fn(
        &mut self,
        b: &mut Body,
        node: &HCore,
        fv: &FnVal,
        args: &[&HCore],
        scope: &mut Vec<Entry>,
    ) -> R<(MExpr, MTy)> {
        if args.len() != fv.params.len() {
            return Err(fn_value(&b.who));
        }
        match &fv.key {
            FnKey::Named(m, inst) => self.call(b, node, *m, Inst::Mono(inst.clone()), args, scope),
            FnKey::Builtin(name, inst) => {
                let op = builtin(name).ok_or_else(|| cannot_follow(&b.who))?;
                let (es, ts) = self.args(b, args, scope)?;
                self.builtin_call(b, node, op, inst, es, ts)
            }
            FnKey::Lambda(f) => {
                let (es, ts) = self.args(b, args, scope)?;
                if ts != fv.params {
                    return Err(cannot_follow(&b.who));
                }
                let mut all: Vec<MExpr> = fv.captures.iter().map(|&p| var_at(scope, p)).collect();
                all.extend(es);
                Ok((MExpr::Call(*f, all), fv.ret.clone()))
            }
        }
    }

    /// V5.1 P-1: in a definition's program (V6 A12), refuses a use of `m` that would leave its
    /// requires rows unchecked, when it has any; `why` words the reason from `m`'s name.
    pub(super) fn unchecked_rows(
        &mut self,
        m: MemberRef,
        why: impl FnOnce(&str) -> String,
    ) -> R<()> {
        if !self.inline_only || self.rows_of(m).is_empty() {
            return Ok(());
        }
        Err(no(why(&self.term_name(m)?)))
    }

    /// V5.1 P-1: definition `m` at `inst` as a known function argument passed from body `b`.
    /// In a definition's program (V6 A12) one with requires rows is not attempted: the copy's
    /// call of it is no call site, so nothing would check its rows, yet its own divisions are
    /// posed under them (A19).
    pub(super) fn named_fn(
        &mut self,
        b: &mut Body,
        m: MemberRef,
        def: &HDef,
        inst: Vec<MTy>,
    ) -> R<FnVal> {
        // V5.1 P-1: the enclosing member's own group, passed from a div-absorbed body, may
        // close a cycle whose `div` the callee's row absorbed, as a call of it would.
        if b.div_absorbed && Some(m.hash) == b.group() {
            return Err(recursive_absorbed(&b.who));
        }
        self.unchecked_rows(m, |c| {
            format!(
                "passes {c}, which has requires rows, as a function argument in {}",
                b.who
            )
        })?;
        let (params, ret) = self.signature(m, def, &inst)?;
        // The copy calls it: it is reached from here.
        if Some(m.hash) != b.group() {
            b.callees.push(m);
        }
        Ok(FnVal {
            key: FnKey::Named(m, inst),
            params,
            ret,
            captures: Vec::new(),
            depth: 0,
        })
    }

    /// V5.1 P-1 (D2): the known function argument `a`, passed where the callee expects a
    /// function of type `want` (an `HTy::Fun` chain), or None when it is not one: a definition
    /// or a whitelisted builtin of `want`'s arity, a lambda literal of that arity (lifted with
    /// its captures, [`Self::lift`]), or a variable bound to a known function or to a spec's
    /// subject.
    pub(super) fn known_fn(
        &mut self,
        b: &mut Body,
        a: &HCore,
        want: &HTy,
        scope: &[Entry],
    ) -> R<Option<FnVal>> {
        let n = fun_arity(want);
        match a {
            HCore::Var { index, .. } => match self.lookup(scope, *index, &b.who)? {
                (Entry::Fn(fv), _) if fv.params.len() == n => Ok(Some(fv.clone())),
                (Entry::Alias(m, inst), _) => {
                    let (m, inst) = (*m, inst.clone());
                    let (g, i) = self.def(m)?;
                    if arity(&g[i].body) != n {
                        return Ok(None);
                    }
                    self.named_fn(b, m, &g[i], inst).map(Some)
                }
                _ => Ok(None),
            },
            HCore::Ref { target, inst } => {
                let m = match target {
                    TermRef::Def { group, index } => MemberRef {
                        hash: *group,
                        idx: *index,
                    },
                    TermRef::Local(i) => MemberRef {
                        hash: b.group().ok_or_else(|| cannot_follow(&b.who))?,
                        idx: *i,
                    },
                };
                let (g, i) = self.def(m)?;
                let def = &g[i];
                // A reference of another arity is a constant that computes a function.
                // A same-group reference without its instance (the arguments fix it at a
                // call) is not followed. Both give the call's "not a known function" reason.
                if arity(&def.body) != n || inst.len() != def.scheme.first_order.len() {
                    return Ok(None);
                }
                let minst = self.tys(inst, &b.subst, &b.who)?;
                self.named_fn(b, m, def, minst).map(Some)
            }
            HCore::Builtin { name, inst } => {
                // As at a direct call: canonical-via first, then outside the whitelist (A3)
                // the builtin is the offender.
                self.structural(b, name, inst)?;
                let Some(op) = builtin(name) else {
                    return Err(no(format!("uses `{name}` in {}", b.who)));
                };
                if op.arity() != n {
                    return Ok(None);
                }
                let minst = self.tys(inst, &b.subst, &b.who)?;
                let (params, ret) = op.signature(&minst).ok_or_else(|| cannot_follow(&b.who))?;
                Ok(Some(FnVal {
                    key: FnKey::Builtin(name.clone(), minst),
                    params,
                    ret,
                    captures: Vec::new(),
                    depth: 0,
                }))
            }
            HCore::Lam { .. } if arity(a) == n => {
                let absorbed = spine_has_div(want);
                self.lift(b, a, scope, absorbed).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// V5.1 P-1: lambda `lam`, met in body `b` under `scope`, lifted to a function instance
    /// (registered and filled at once) and returned as a known function. Its parameters are
    /// the values it captures, in ascending scope position, then its own. A captured known
    /// function brings its own captures along; a captured subject alias is carried as is.
    ///
    /// The body is walked under a synthetic scope as long as `scope` ([`synthetic_scope`]), so
    /// its de Bruijn indices need no rewriting and its value indices count exactly the
    /// instance's parameters. Its division sites are the lambda's (`fun` is the lifted
    /// instance), placed by the enclosing member's source map. Its result type is the one its
    /// body synthesises; `call` checks it against the callee's parameter. Its depth (D1) is
    /// the enclosing instance's. `absorbed`: the parameter it is passed for already has `div`,
    /// so its own would leave no trace ([`Body::div_absorbed`]).
    pub(super) fn lift(
        &mut self,
        b: &mut Body,
        lam: &HCore,
        scope: &[Entry],
        absorbed: bool,
    ) -> R<FnVal> {
        let keep = self.captured(lam, scope, &b.who)?;
        let captures: Vec<usize> = (0..scope.len())
            .filter(|&p| keep[p] && is_value(&scope[p]))
            .collect();
        let depth = b.fun.map_or(0, |f| self.funs[f].depth);
        let key: LambdaKey = (b.fun, b.axiom, lam as *const HCore);
        // Each body is walked once per instance (an axiom's once per axiom, which the key
        // names: two callees may share one prop member, and each axiom's lambdas call its own
        // callee), and a lambda literal is classified once per walk, so a hit here means the
        // walk revisited a node: it gets the instance lifted the first time, not a second copy.
        if let Some(&f) = self.lambda_ix.get(&key) {
            debug_assert!(self.funs[f].params.len() >= captures.len());
            return Ok(self.lambda_val(f, captures, depth));
        }
        let (mut syn, mut params) = synthetic_scope(scope, &keep);
        let mut e = lam;
        while let HCore::Lam { param_ty, body } = e {
            let t = self.ty(param_ty, &b.subst, None, &b.who)?;
            self.sort(&t, &b.who)?;
            syn.push(Entry::Val(t.clone()));
            params.push(t);
            e = body;
        }
        if self.funs.len() >= MAX_FUNS {
            return Err(no("needs too many instances"));
        }
        // Its preorder index in the enclosing member's body, or (a closed expression's) its
        // ordinal among the lambdas lifted so far.
        let at = match self.locate(b, lam) {
            Some((n, _)) => n as usize,
            None => self.funs.iter().filter(|f| f.lambda).count(),
        };
        let outer = match b.fun {
            Some(f) => self.funs[f].display.clone(),
            None => b.who.clone(),
        };
        let f = self.funs.len();
        self.funs.push(MFun {
            // A closed expression has no member; only a definition's instances use theirs.
            member: b.member.unwrap_or(MemberRef {
                hash: Hash([0; 32]),
                idx: 0,
            }),
            inst: b.subst.clone(),
            display: format!("{outer}/fn@{at}"),
            params,
            ret: MTy::Unit,
            body: MExpr::Unit,
            opaque: false,
            fns: Vec::new(),
            lambda: true,
            depth,
            lifted: None,
        });
        self.lambda_ix.insert(key, f);
        let mut lb = Body::new(b.member, Some(f), &b.who, b.subst.clone(), b.root);
        lb.axiom = b.axiom;
        lb.in_lambda = b.calls || b.in_lambda;
        lb.div_absorbed = b.div_absorbed || absorbed;
        lb.located = b.located.take();
        let r = self.expr(&mut lb, e, &mut syn);
        b.located = lb.located.take();
        b.callees.append(&mut lb.callees);
        let (body, ret) = r?;
        self.sort(&ret, &b.who)?;
        self.funs[f].body = body;
        self.funs[f].ret = ret;
        let f = self.share_lambda(f, key);
        Ok(self.lambda_val(f, captures, depth))
    }

    /// Lifted lambda `f`, just filled from the body and `Lam` node `key` names, or an earlier
    /// lambda from the same body whose lifted code is identical, which `f` is then dropped
    /// for.
    ///
    /// The same literal written twice in one body (as std's specs do: `fold/cons` passes
    /// `(fn (acc y) (- acc y))` on both sides) lifts to the same code: then it is the same
    /// function, and sharing it shares the callee's copy, so the two sides unfold alike rather
    /// than needing induction to agree. Captures are passed per call, so two literals that
    /// capture different values may share code too.
    ///
    /// Dropping `f` (popping it) is safe when it is the last instance: then nothing refers to
    /// it. A division site in its body would refer to it, but a site also makes the bodies
    /// differ (each has its own `SiteId`), so such a body is never shared. Instances its walk
    /// registered (nested lambdas, keyed on `Some(f)`; callee copies; `letrec` members, LR1)
    /// would follow it, so it would not be the last; the call sites its walk recorded are
    /// dropped with it. The pointer cache entry for `key` is redirected to the shared
    /// instance. Each axiom has its own `lambdas` key (`(None, Some(ordinal))`), so an axiom's
    /// lambdas are shared only among themselves; members are still compared, as a guard.
    fn share_lambda(&mut self, f: FunId, key: LambdaKey) -> FunId {
        let mine = (key.0, key.1);
        let same = self.lambdas.get(&mine).and_then(|gs| {
            let new = &self.funs[f];
            gs.iter().copied().find(|&g| {
                let old = &self.funs[g];
                old.member == new.member
                    && old.params == new.params
                    && old.ret == new.ret
                    && same_code(&old.body, &new.body)
            })
        });
        match same {
            Some(g) if self.funs.len() == f + 1 => {
                self.funs.pop();
                // V5.1 item 3: its call sites were the last recorded; `g`'s stand for them.
                while self.calls.last().is_some_and(|c| c.fun == Some(f)) {
                    self.calls.pop();
                }
                debug_assert!(self.calls.iter().all(|c| c.fun != Some(f)));
                self.lambda_ix.insert(key, g);
                g
            }
            _ => {
                self.lambdas.entry(mine).or_default().push(f);
                f
            }
        }
    }

    /// Lifted lambda `f` as a known function whose values captured at `captures` are passed
    /// first; `depth` is the enclosing instance's (D1).
    fn lambda_val(&self, f: FunId, captures: Vec<usize>, depth: u32) -> FnVal {
        FnVal {
            key: FnKey::Lambda(f),
            params: self.funs[f].params[captures.len()..].to_vec(),
            ret: self.funs[f].ret.clone(),
            captures,
            depth,
        }
    }

    /// V5.1 P-1: matches function type `h` (in `m`'s variables, bound in `binds`) against the
    /// known function `fv`'s signature ([`peel`]).
    pub(super) fn unify_fn(
        &self,
        h: &HTy,
        fv: &FnVal,
        binds: &mut [Option<MTy>],
        who: &str,
    ) -> R<bool> {
        let Some((ps, r)) = peel(h, fv.params.len()) else {
            return Ok(false);
        };
        for (p, want) in ps.into_iter().zip(&fv.params) {
            if !self.unify(p, want, binds, None, who)? {
                return Ok(false);
            }
        }
        self.unify(r, &fv.ret, binds, None, who)
    }

    /// V5.1 P-1: function type `h` as the signature of a function of `n` parameters, under
    /// `inst` ([`peel`]).
    pub(super) fn fn_sig(
        &mut self,
        h: &HTy,
        n: usize,
        inst: &[MTy],
        who: &str,
    ) -> R<(Vec<MTy>, MTy)> {
        let (ps, r) = peel(h, n).ok_or_else(|| cannot_follow(who))?;
        let mut params = Vec::with_capacity(n);
        for p in ps {
            params.push(self.ty(p, inst, None, who)?);
        }
        Ok((params, self.ty(r, inst, None, who)?))
    }

    /// V5.1 P-1: member `m`'s copy at `inst` specialised for the known function arguments
    /// `fns` (by parameter position), registered on first sight. Its parameters are `caps`
    /// (the arguments' captured values' types, in order), then the non-function parameters.
    /// Deeper than [`MAX_SPEC_DEPTH`] (D1) is not attempted; `who` names the caller.
    pub(super) fn specialised(
        &mut self,
        m: MemberRef,
        def: &HDef,
        inst: Vec<MTy>,
        fns: Vec<(usize, FnVal)>,
        caps: Vec<MTy>,
        who: &str,
    ) -> R<FunId> {
        let keys: Vec<(usize, FnKey)> = fns.iter().map(|(k, fv)| (*k, fv.key.clone())).collect();
        let key = (m, inst, keys);
        if let Some(f) = self.fun_ix.get(&key) {
            return Ok(*f);
        }
        let (m, inst, keys) = key;
        let depth = 1 + fns.iter().map(|(_, fv)| fv.depth).max().unwrap_or(0);
        if depth > MAX_SPEC_DEPTH {
            return Err(no(format!(
                "specialises function arguments too deeply in {who}"
            )));
        }
        let name = self.term_name(m)?;
        let skip: Vec<usize> = fns.iter().map(|(k, _)| *k).collect();
        let (rest, ret) = self.signature_without(m, def, &inst, &skip)?;
        let mut shown = Vec::with_capacity(keys.len());
        for (_, k) in &keys {
            shown.push(match k {
                FnKey::Named(n, _) => self.term_name(*n)?,
                FnKey::Builtin(n, _) => n.clone(),
                FnKey::Lambda(l) => format!("fn@{}", self.funs[*l].display),
            });
        }
        let display = format!("{}{{{}}}", self.with_args(&name, &inst), shown.join(","));
        // The captures become the copy's leading parameters, in order.
        let mut next = 0;
        let rebased = fns
            .into_iter()
            .map(|(k, mut fv)| {
                let n = fv.captures.len();
                fv.captures = (next..next + n).collect();
                next += n;
                (k, fv)
            })
            .collect();
        let params = caps.into_iter().chain(rest).collect();
        let f = self.register((m, inst, keys), display, params, ret, false, depth)?;
        self.spec_fns.insert(f, rebased);
        Ok(f)
    }
}

/// Whether `a` and `b` are the same code but for their call sites' ids (V5.1 item 3): a call
/// site is a transparent wrapper, and each walk records its own. Obligation sites' ids
/// (division and `int->char`) count, so a body with one is never shared (see `share_lambda`).
fn same_code(a: &MExpr, b: &MExpr) -> bool {
    let all = |xs: &[MExpr], ys: &[MExpr]| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_code(x, y))
    };
    match (a, b) {
        (MExpr::Site(_, x), MExpr::Site(_, y)) => same_code(x, y),
        (MExpr::Call(f, xs), MExpr::Call(g, ys)) => f == g && all(xs, ys),
        (MExpr::Prim(p, xs), MExpr::Prim(q, ys)) => p == q && all(xs, ys),
        (MExpr::Ctor(d, i, xs), MExpr::Ctor(e, j, ys)) => d == e && i == j && all(xs, ys),
        (MExpr::Div(o, s, x1, x2), MExpr::Div(p, t, y1, y2)) => {
            o == p && s == t && same_code(x1, y1) && same_code(x2, y2)
        }
        (MExpr::IntToChar(s, x), MExpr::IntToChar(t, y)) => s == t && same_code(x, y),
        (MExpr::Eq(t, x1, x2), MExpr::Eq(u, y1, y2))
        | (MExpr::Compare(t, x1, x2), MExpr::Compare(u, y1, y2))
        | (MExpr::Let(t, x1, x2), MExpr::Let(u, y1, y2)) => {
            t == u && same_code(x1, y1) && same_code(x2, y2)
        }
        (MExpr::If(x1, x2, x3), MExpr::If(y1, y2, y3)) => {
            same_code(x1, y1) && same_code(x2, y2) && same_code(x3, y3)
        }
        (MExpr::Match(t, x, xs), MExpr::Match(u, y, ys)) => {
            t == u
                && same_code(x, y)
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((p, x), (q, y))| p == q && same_code(x, y))
        }
        _ => a == b,
    }
}

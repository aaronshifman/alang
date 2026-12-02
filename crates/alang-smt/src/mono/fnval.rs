//! V5.1 P-1: mono's known function values. A call whose callee takes a function argument that
//! is known statically (a definition, a whitelisted builtin, a lambda literal with its captures,
//! or a function parameter of a specialised copy) calls the callee's copy specialised for it.

use std::collections::BTreeSet;

use super::*;

/// The de Bruijn value index of the value binder at absolute scope position `pos`.
pub(super) fn var_at(scope: &[Entry], pos: usize) -> MExpr {
    let k = scope[pos + 1..].iter().filter(|e| is_value(e)).count();
    MExpr::Var(k as u32)
}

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

impl<'a, 'p> Mono<'a, 'p> {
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
            HCore::Lam { .. } if arity(a) == n => self.lift(b, a, scope).map(Some),
            _ => Ok(None),
        }
    }

    /// V5.1 P-1: lambda `lam`, met in body `b` under `scope`, lifted to a function instance
    /// (registered and filled at once) and returned as a known function. Its parameters are
    /// the values it captures, in ascending scope position, then its own. A captured known
    /// function brings its own captures along; a captured subject alias is carried as is.
    ///
    /// The body is walked under a synthetic scope as long as `scope`: each captured position
    /// holds its entry, every other one [`Entry::Hole`], so its de Bruijn indices need no
    /// rewriting and its value indices count exactly the instance's parameters. Its division
    /// sites are the lambda's (`fun` is the lifted instance), placed by the enclosing member's
    /// source map. Its result type is the one its body synthesises; `call` checks it against
    /// the callee's parameter. Its depth (D1) is the enclosing instance's.
    pub(super) fn lift(&mut self, b: &mut Body, lam: &HCore, scope: &[Entry]) -> R<FnVal> {
        let mut free = BTreeSet::new();
        free_vars(lam, 0, &mut free);
        let mut keep = vec![false; scope.len()];
        let mut todo = Vec::with_capacity(free.len());
        for i in free {
            let pos = scope
                .len()
                .checked_sub(1 + i as usize)
                .ok_or_else(|| cannot_follow(&b.who))?;
            todo.push(pos);
        }
        while let Some(p) = todo.pop() {
            if std::mem::replace(&mut keep[p], true) {
                continue;
            }
            match &scope[p] {
                Entry::Fn(fv) => todo.extend(&fv.captures),
                // A call of a `letrec` member (LR1) passes its group's captures.
                Entry::Rec { group, .. } => todo.extend(&self.groups[*group].caps),
                Entry::Hole | Entry::Hidden => return Err(cannot_follow(&b.who)),
                Entry::Val(_) | Entry::Alias(..) => {}
            }
        }
        let captures: Vec<usize> = (0..scope.len())
            .filter(|&p| keep[p] && is_value(&scope[p]))
            .collect();
        let depth = b.fun.map_or(0, |f| self.funs[f].depth);
        let key = (b.fun, b.axiom, lam as *const HCore);
        if let Some(&f) = self.lambda_ix.get(&key) {
            return Ok(FnVal {
                key: FnKey::Lambda(f),
                params: self.funs[f].params[captures.len()..].to_vec(),
                ret: self.funs[f].ret.clone(),
                captures,
                depth,
            });
        }
        let mut params = Vec::new();
        let mut syn = Vec::with_capacity(scope.len() + arity(lam));
        for (p, e) in scope.iter().enumerate() {
            if !keep[p] {
                syn.push(Entry::Hole);
                continue;
            }
            if let Entry::Val(t) = e {
                params.push(t.clone());
            }
            syn.push(e.clone());
        }
        let ncaps = params.len();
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
            params: params.clone(),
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
        lb.in_lambda = b.calls || b.in_lambda || b.local_calls;
        lb.located = b.located.take();
        let r = self.expr(&mut lb, e, &mut syn);
        b.located = lb.located.take();
        b.callees.append(&mut lb.callees);
        let (body, ret) = r?;
        self.sort(&ret, &b.who)?;
        // The same literal written twice in one body (as std's specs do: `fold/cons` passes
        // `(fn (acc y) (- acc y))` on both sides) lifts to the same code: then it is the same
        // function, and sharing it shares the callee's copy, so the two sides unfold alike
        // rather than needing induction to agree. Only identical code is shared, so never a
        // body with a division site (each has its own `SiteId`), nor one whose walk added an
        // instance (it is then not the last one).
        let mine = (key.0, key.1);
        let same = self.lifted.get(&mine).and_then(|gs| {
            gs.iter().copied().find(|&g| {
                let h = &self.funs[g];
                h.member == self.funs[f].member
                    && h.params == params
                    && h.ret == ret
                    && h.body == body
            })
        });
        let f = match same {
            Some(g) if self.funs.len() == f + 1 => {
                self.funs.pop();
                self.lambda_ix.insert(key, g);
                g
            }
            _ => {
                self.funs[f].body = body;
                self.funs[f].ret = ret.clone();
                self.lifted.entry(mine).or_default().push(f);
                f
            }
        };
        Ok(FnVal {
            key: FnKey::Lambda(f),
            params: params.split_off(ncaps),
            ret,
            captures,
            depth,
        })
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

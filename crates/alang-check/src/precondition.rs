//! Call-site precondition checks (spec §5, V6 A11, A12): under `prove`, each call in a checked
//! implementation's own body to a callee with `requires` rows is asked of the solver, once per
//! row: can evaluating the body reach that call with the row false? A `sat` model is replayed
//! in the interpreter, the call guarded by the row, and only a replay that confirms it is a
//! `spec.precondition` warning; one that does not is `check.smt_mismatch`. Never an error, and
//! never a change of evidence. Results are cached by caller and the requires rows checked.
//!
//! mono, the encoder and model decoding recurse: everything here runs on the call's
//! [`alang_smt::STACK`]-sized thread, as `check` with `prove` does.

use std::time::Instant;

use alang_smt::{Answer, ENCODING_VERSION, Query, Sexp, decode, encode, mono, query};
use alang_store::{Codebase, EvalContext, HCore, Hash, MemberRef, PreconditionRecord, TermRef};
use alang_syntax::{Diagnostic, Lit};

use crate::harness::{Harness, Trial, reference};
use crate::prove::combine::{Proving, SMT_MISMATCH};
use crate::prove::requires_of;
use crate::run::{CheckConfig, Warning, stopped};
use crate::val::Val;

/// The warning code of a call that may break its callee's requires row.
pub(crate) const PRECONDITION: &str = "spec.precondition";

/// The message a replay's panic carries: the call reached with its row false.
const PANIC: &str = "alang-precondition";

/// The provider a definition's program is built with: requires rows only (A12: nothing is
/// abstracted).
struct Rows<'a>(&'a Codebase);

impl mono::Specs for Rows<'_> {
    fn interface(&mut self, _: MemberRef) -> Option<Vec<alang_store::PropInfo>> {
        None
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        requires_of(self.0, callee)
    }
}

/// Spec §5 (A11, A12): the precondition warnings of `callers` (each a spec's target name and
/// its implementation), in order, by solver queries replayed in the interpreter, with cached
/// rows reused. A caller without warnings is left out. Runs on the call's STACK thread; stops
/// once `deadline` passes or the call is halted.
pub(crate) fn preconditions(
    cb: &mut Codebase,
    cx: &EvalContext,
    pv: &mut Proving,
    callers: &[(String, MemberRef)],
    cfg: &CheckConfig,
    deadline: Instant,
) -> Result<Vec<(String, Vec<Warning>)>, Diagnostic> {
    let mut out = Vec::new();
    for (name, caller) in callers {
        if stopped(deadline, &cfg.trial) {
            break;
        }
        let ws = caller_checks(cb, cx, pv, name, *caller, cfg, deadline)?;
        if !ws.is_empty() {
            out.push((name.clone(), ws));
        }
    }
    Ok(out)
}

/// The key of a definition's checks (A12): the encoding version and each site's requires rows'
/// members, in site order. The caller's own hash, the row's other half, covers its code.
fn key_of(prog: &mono::Program) -> Hash {
    let mut bytes = b"alang-precondition\0".to_vec();
    bytes.extend_from_slice(&ENCODING_VERSION.to_le_bytes());
    for site in &prog.calls {
        bytes.extend_from_slice(&(site.requires.len() as u32).to_le_bytes());
        for (_, f) in &site.requires {
            let m = prog.funs[*f].member;
            bytes.extend_from_slice(&m.hash.0);
            bytes.extend_from_slice(&m.idx.to_le_bytes());
        }
    }
    Hash::of(&bytes)
}

fn warning(code: &str, message: String) -> Warning {
    Warning {
        code: code.into(),
        message,
    }
}

/// The warnings of one caller: from its cached row, or from its queries (then cached when
/// every one was decided and every `sat` confirmed). A caller outside the fragment (mono
/// declines it, or one of its divisions is not proved safe) is skipped silently.
fn caller_checks(
    cb: &mut Codebase,
    cx: &EvalContext,
    pv: &mut Proving,
    name: &str,
    caller: MemberRef,
    cfg: &CheckConfig,
    deadline: Instant,
) -> Result<Vec<Warning>, Diagnostic> {
    let Ok(prog) = mono::definition(cb, caller, name, &mut Rows(cb)) else {
        return Ok(Vec::new());
    };
    if prog.calls.is_empty() {
        return Ok(Vec::new());
    }
    let key = key_of(&prog);
    if let Some(row) = cb.precondition_check(caller, key)?
        && row.encoding == ENCODING_VERSION
        && let Ok(messages) = serde_json::from_str::<Vec<String>>(&row.warnings)
    {
        return Ok(messages
            .into_iter()
            .map(|m| warning(PRECONDITION, m))
            .collect());
    }
    let enc = encode::encode(&prog, pv.prover.options());
    // A12: each query gets the per-property budget, capped by what the call has left.
    let budget = |pv: &Proving| {
        pv.prover
            .time()
            .min(deadline.saturating_duration_since(Instant::now()))
    };
    // A12: only a definition in V5's fragment, every division proved safe.
    for o in query::definedness(&prog, &enc) {
        if stopped(deadline, &cfg.trial) {
            return Ok(Vec::new());
        }
        let b = budget(pv);
        match pv.prover.ask(&o.query, b) {
            Ok(r) if matches!(r.answer, Answer::Unsat) => {}
            _ => return Ok(Vec::new()),
        }
    }
    let job = Job {
        cb,
        cx,
        prog: &prog,
        enc: &enc,
        name,
        caller,
        cfg,
    };
    let mut found = Vec::new();
    let mut complete = true;
    'sites: for site in 0..prog.calls.len() {
        for row in 0..prog.calls[site].requires.len() {
            if stopped(deadline, &cfg.trial) {
                complete = false;
                break 'sites;
            }
            let q = query::precondition(&prog, &enc, site, row);
            let b = budget(pv);
            let reply = match pv.prover.ask(&q, b) {
                Ok(r) => r,
                Err(_) => return Ok(found),
            };
            match reply.answer {
                Answer::Unsat => {}
                Answer::Sat => {
                    let values = reply.values.unwrap_or_default();
                    match job.replay(pv, site, row, &q, &values)? {
                        Replayed::Confirmed(m) => found.push(warning(PRECONDITION, m)),
                        Replayed::Mismatch(m) => {
                            found.push(warning(SMT_MISMATCH, m));
                            complete = false;
                        }
                        Replayed::Undecided => complete = false,
                    }
                }
                Answer::Unknown(_) | Answer::Timeout | Answer::Cancelled => complete = false,
            }
        }
    }
    let label = pv.prover.running_label().map(str::to_string);
    if complete
        && !pv.prover.sabotaged()
        && let Some(solver) = label
    {
        let messages: Vec<&str> = found.iter().map(|w| w.message.as_str()).collect();
        cb.record_precondition_check(&PreconditionRecord {
            caller,
            key,
            solver,
            encoding: ENCODING_VERSION,
            warnings: serde_json::to_string(&messages).unwrap_or_else(|_| "[]".into()),
        })?;
    }
    Ok(found)
}

/// What replaying one `sat` model gave.
enum Replayed {
    /// The call is reached with its row false: the warning's message.
    Confirmed(String),
    /// The interpreter disagrees: the mismatch's message.
    Mismatch(String),
    /// Nothing to say (a model that does not decode, a halted replay).
    Undecided,
}

/// One caller's encoded program, and what its models are replayed with.
struct Job<'a> {
    cb: &'a Codebase,
    cx: &'a EvalContext,
    prog: &'a mono::Program,
    enc: &'a encode::Encoded,
    name: &'a str,
    caller: MemberRef,
    cfg: &'a CheckConfig,
}

impl Job<'_> {
    /// Replays the model `values` (the inputs, then the call's arguments) of query `q`, about
    /// row `row` at call site `site`: the caller's body, its call guarded by the row (a panic
    /// when it is false), run on the model's inputs.
    fn replay(
        &self,
        pv: &Proving,
        site: usize,
        row: usize,
        q: &Query,
        values: &[Sexp],
    ) -> Result<Replayed, Diagnostic> {
        let call = &self.prog.calls[site];
        let (row_name, row_fun) = &call.requires[row];
        let n = self.prog.params.len();
        if values.len() != n + call.args.len() {
            return Ok(Replayed::Undecided);
        }
        let tys = self.prog.params.iter().chain(&call.args);
        let Ok(vals) = tys
            .zip(values)
            .map(|(t, v)| {
                decode::decode(self.prog, self.enc, t, v).and_then(|s| pv.names.to_val(&s))
            })
            .collect::<Result<Vec<Val>, String>>()
        else {
            return Ok(Replayed::Undecided);
        };
        let (inputs, args) = vals.split_at(n);
        let shown: Vec<String> = args.iter().map(Val::source).collect();
        let claim = format!(
            "`{}` calls `{}` at {} with ({}), which `{}/{row_name}` rejects",
            self.name,
            call.callee,
            call.path,
            shown.join(", "),
            call.callee
        );
        let row_member = self.prog.funs[*row_fun].member;
        let trial = match self.harness(call.node, row_member, inputs) {
            Ok(h) => h.run(inputs, Instant::now() + h.trial_timeout()),
            Err(ds) => Trial::Fail(ds.first().map(|d| format!("{}: {}", d.code, d.message))),
        };
        let outcome = match &trial {
            Trial::Fail(Some(f)) if *f == format!("eval.panic: {PANIC}") => {
                return Ok(Replayed::Confirmed(claim));
            }
            // The call's halt cut the replay short: it says nothing.
            Trial::Budget(f) if f.starts_with("eval.cancelled") => {
                return Ok(Replayed::Undecided);
            }
            Trial::Pass | Trial::Fail(None) => "never reaches that call with the row false".into(),
            Trial::Fail(Some(f)) | Trial::Budget(f) => format!("stops with {f}"),
        };
        Ok(Replayed::Mismatch(format!(
            "the solver says {claim}, but replayed in the interpreter `{}` {outcome}, so the SMT encoding is wrong (an alang bug); no warning given{}",
            self.name,
            pv.prover.dump_suffix(
                &format!("{}/{}", self.name, call.path),
                "a precondition model does not replay",
                q,
                values
            )
        )))
    }

    /// The caller lowered with the call at `node` replaced by
    /// `(if (ROW args…) CALL (panic "alang-precondition"))`, its own group's references made
    /// global, wrapped as `(fn (x…) (let ((_ BODY)) true))`, with the data groups `inputs` hold.
    fn harness(
        &self,
        node: alang_store::NodeId,
        row: MemberRef,
        inputs: &[Val],
    ) -> Result<Harness, Vec<Diagnostic>> {
        let group = self.cb.term_group(&self.caller.hash).map_err(|d| vec![d])?;
        let def = group
            .get(self.caller.idx as usize)
            .ok_or_else(|| vec![Diagnostic::new("internal", "member index out of range")])?;
        let row_ref = reference(self.cb, row)?;
        let mut at = 0;
        let guarded = rebuild(&def.body, &mut at, node, self.caller.hash, &|call| {
            let mut args = Vec::new();
            let mut h = &call;
            while let HCore::App(f, a) = h {
                args.push((**a).clone());
                h = f;
            }
            args.reverse();
            let cond = args
                .into_iter()
                .fold(row_ref.clone(), |f, a| HCore::App(Box::new(f), Box::new(a)));
            let panic = HCore::App(
                Box::new(HCore::Builtin {
                    name: "panic".into(),
                    inst: vec![alang_store::HTy::Con(
                        alang_store::TyRef::Builtin("Int".into()),
                        vec![],
                    )],
                }),
                Box::new(HCore::Lit(Lit::Str(PANIC.into()))),
            );
            HCore::If(Box::new(cond), Box::new(call), Box::new(panic))
        });
        let body = wrap(guarded, self.prog.params.len());
        let mut extra = Vec::new();
        for v in inputs {
            data_groups(v, &mut extra);
        }
        extra.sort();
        extra.dedup();
        let config = self.cfg.trial.clone();
        Harness::from_body(self.cb, self.cx, body, None, &extra, &config)
    }
}

/// `e` rebuilt (its preorder index counted from `at`), with every `TermRef::Local(i)` made
/// `Def{group, i}`, and the node of index `target` replaced by `replace` of it.
fn rebuild(
    e: &HCore,
    at: &mut u32,
    target: alang_store::NodeId,
    group: Hash,
    replace: &dyn Fn(HCore) -> HCore,
) -> HCore {
    let me = *at;
    *at += 1;
    let mut go = |x: &HCore| Box::new(rebuild(x, at, target, group, replace));
    let out = match e {
        HCore::Ref {
            target: TermRef::Local(i),
            inst,
        } => HCore::Ref {
            target: TermRef::Def { group, index: *i },
            inst: inst.clone(),
        },
        HCore::Lit(_)
        | HCore::Var { .. }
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
            args: args.iter().map(|a| *go(a)).collect(),
        },
        HCore::App(f, a) => {
            let f = go(f);
            HCore::App(f, go(a))
        }
        HCore::Lam { param_ty, body } => HCore::Lam {
            param_ty: param_ty.clone(),
            body: go(body),
        },
        HCore::Let {
            tparams,
            value,
            body,
        } => {
            let value = go(value);
            HCore::Let {
                tparams: tparams.clone(),
                value,
                body: go(body),
            }
        }
        HCore::If(c, t, f) => {
            let c = go(c);
            let t = go(t);
            HCore::If(c, t, go(f))
        }
        HCore::Match {
            scrut,
            scrut_ty,
            arms,
        } => {
            let scrut = go(scrut);
            HCore::Match {
                scrut,
                scrut_ty: scrut_ty.clone(),
                arms: arms.iter().map(|(p, b)| (p.clone(), *go(b))).collect(),
            }
        }
        HCore::Quote(b) => HCore::Quote(go(b)),
        HCore::Splice(b) => HCore::Splice(go(b)),
        HCore::Handle {
            effect,
            inst,
            body,
            clauses,
            ret,
        } => {
            let body = go(body);
            let clauses = clauses.iter().map(|c| *go(c)).collect();
            HCore::Handle {
                effect: *effect,
                inst: inst.clone(),
                body,
                clauses,
                ret: ret.as_deref().map(&mut go),
            }
        }
    };
    if me == target { replace(out) } else { out }
}

/// `(fn (x…) (let ((_ BODY)) true))` of a definition `(fn (x…) BODY)` with `n` parameters.
fn wrap(e: HCore, n: usize) -> HCore {
    match e {
        HCore::Lam { param_ty, body } if n > 0 => HCore::Lam {
            param_ty,
            body: Box::new(wrap(*body, n - 1)),
        },
        body => HCore::Let {
            tparams: Vec::new(),
            value: Box::new(body),
            body: Box::new(HCore::Lit(Lit::Bool(true))),
        },
    }
}

/// The data groups of every constructor `v` holds, into `out`.
fn data_groups(v: &Val, out: &mut Vec<Hash>) {
    let mut work = vec![v];
    while let Some(v) = work.pop() {
        match v {
            Val::Ctor { ty, args, .. } => {
                out.push(ty.0);
                work.extend(args);
            }
            Val::Array(xs) => work.extend(xs),
            _ => {}
        }
    }
}

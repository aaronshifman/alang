//! Call-site precondition checks (spec §5, V6 A11, A12, A18–A20): under `prove`, each call in
//! a checked implementation's own body to a callee with `requires` rows is asked of the
//! solver, once per row: can evaluating the body (on inputs meeting the implementation's own
//! requires, A18) reach that call with the row false? A `sat` model is replayed in the
//! interpreter, the call guarded by the row, and only a replay that confirms it is a
//! `spec.precondition` warning; one that disagrees is `check.smt_mismatch`. Never an error,
//! and never a change of evidence. Results are cached by caller and the requires rows checked,
//! as structure (site, row, arguments), and rendered with the names of the moment.
//!
//! mono, the encoder and model decoding recurse: everything here runs on the call's
//! [`alang_smt::STACK`]-sized thread, as `check` with `prove` does.

use std::collections::HashMap;
use std::time::{Duration, Instant};

use alang_smt::{Answer, ENCODING_VERSION, Query, Sexp, decode, encode, mono, query};
use alang_store::{
    Codebase, EvalContext, HCore, HRecBind, Hash, MemberRef, PreconditionRecord, TermRef,
};
use alang_syntax::{Diagnostic, Lit};
use serde::{Deserialize, Serialize};

use crate::harness::{Extra, Harness, Trial, reference};
use crate::prove::combine::{Proving, SMT_MISMATCH};
use crate::prove::{requires_named, requires_of};
use crate::run::{CheckConfig, UncheckedCaller, Warning, halted, stopped};
use crate::val::Val;

/// The warning code of a call that may break its callee's requires row.
pub(crate) const PRECONDITION: &str = "spec.precondition";

/// The message a replay's panic carries: the call reached with its row false.
const PANIC: &str = "alang-precondition";

/// The most a definedness obligation of a call-site check gets (after Task 5): a caller
/// whose divisions take longer is skipped, and the time is left for the queries.
const OBLIGATION_CAP: Duration = Duration::from_secs(1);

/// The provider a definition's program is built with: requires rows only (A12: nothing is
/// abstracted). The caller's own rows (A18) are its target's, by name: a member under two
/// names has each name's spec.
struct Rows<'a> {
    cb: &'a Codebase,
    caller: MemberRef,
    own: Vec<(String, MemberRef)>,
}

impl mono::Specs for Rows<'_> {
    fn interface(&mut self, _: MemberRef) -> Option<Vec<alang_store::PropInfo>> {
        None
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        if callee == self.caller {
            return self.own.clone();
        }
        requires_of(self.cb, callee)
    }
}

/// What the call-site checks of a `check` call found.
pub(crate) struct Prechecks {
    /// Per caller name, its warnings (callers without any left out), in order.
    pub(crate) warnings: Vec<(String, Vec<Warning>)>,
    /// The callers with call sites whose checks could not run or were undecided (A20).
    pub(crate) unchecked: Vec<UncheckedCaller>,
}

/// Spec §5 (A11, A12, A20): the precondition warnings of `callers` (each a spec's target name
/// and its implementation), in order, by solver queries replayed in the interpreter, with
/// cached rows reused, and the callers that could not be checked. A member under two names is
/// checked once per name (the memo key holds the name: each name's own requires, A18, apply).
/// Runs on the call's STACK thread; stops once `deadline` passes or the call is halted. Never
/// fails: a store error loses a warning, never the check.
pub(crate) fn preconditions(
    cb: &mut Codebase,
    cx: &EvalContext,
    pv: &mut Proving,
    callers: &[(String, MemberRef)],
    cfg: &CheckConfig,
    deadline: Instant,
) -> Prechecks {
    // By name too: the caller's own requires (A18) are its target's.
    let mut memo: HashMap<(&str, MemberRef), Outcome> = HashMap::new();
    let mut out = Prechecks {
        warnings: Vec::new(),
        unchecked: Vec::new(),
    };
    for (name, caller) in callers {
        let at = (name.as_str(), *caller);
        let o = &*memo
            .entry(at)
            .or_insert_with(|| caller_checks(cb, cx, pv, name, *caller, cfg, deadline));
        let ws = o.warnings(name);
        if !ws.is_empty() {
            out.warnings.push((name.clone(), ws));
        }
        if let Some(reason) = &o.unchecked {
            out.unchecked.push(UncheckedCaller {
                caller: name.clone(),
                reason: reason.clone(),
            });
        }
    }
    // Without a solver nothing was checked, and `check.no_solver` says so (A20).
    if !out.unchecked.is_empty() && pv.prover.unavailable() {
        out.unchecked.clear();
    }
    out
}

/// The reason of a caller the call had no time left for.
const CALL_OUT_OF_TIME: &str = "out of time for this call";

/// Whether `caller`'s body refers directly to a callee with requires rows: the cheap scan that
/// decides whether it is worth a program at all. A definition has no aliases (only a spec
/// property binds its subject), so its calls are `Ref`s. A store error counts as none.
fn direct_requires(cb: &Codebase, caller: MemberRef) -> bool {
    let Ok(group) = cb.term_group(&caller.hash) else {
        return false;
    };
    let Some(def) = group.get(caller.idx as usize) else {
        return false;
    };
    let mut seen = Vec::new();
    def.body.preorder().into_iter().any(|n| {
        let m = match n {
            HCore::Ref {
                target: TermRef::Def { group, index },
                ..
            } => MemberRef {
                hash: *group,
                idx: *index,
            },
            HCore::Ref {
                target: TermRef::Local(i),
                ..
            } => MemberRef {
                hash: caller.hash,
                idx: *i,
            },
            _ => return false,
        };
        if seen.contains(&m) {
            return false;
        }
        seen.push(m);
        !requires_of(cb, m).is_empty()
    })
}

/// The key of a definition's checks (A12): the encoding version and each site's requires rows'
/// members, in site order. Then the members of every row it assumes (A18: the caller's own,
/// A19: its callees' under their divisions), in order: they decide which queries are posed. The caller's own hash, the row's other half, covers its code. The
/// encoding version is in the key, so a row never needs its `encoding` column compared.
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
    bytes.extend_from_slice(&(prog.assumes.len() as u32).to_le_bytes());
    for (at, f) in &prog.assumes {
        bytes.push(u8::from(at.is_some()));
        let m = prog.funs[*f].member;
        bytes.extend_from_slice(&m.hash.0);
        bytes.extend_from_slice(&m.idx.to_le_bytes());
    }
    Hash::of(&bytes)
}

/// A confirmed violation, as cached: the call site and requires row (indices into the
/// program's [`mono::Program::calls`] and the site's rows) and the arguments, as source.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Found {
    site: usize,
    row: usize,
    args: Vec<String>,
}

/// A model the interpreter disagreed with: where, what it did, and the dump note.
struct Mismatch {
    found: Found,
    outcome: String,
    dump: String,
}

/// One caller member's checks, to be rendered under each of its names.
struct Outcome {
    /// The program the findings index into (None when nothing was checked).
    prog: Option<mono::Program>,
    found: Vec<Found>,
    mismatches: Vec<Mismatch>,
    /// Why some of its checks could not run or were undecided (A20).
    unchecked: Option<String>,
}

impl Outcome {
    /// Nothing to say: no call sites, no solver, or a halt.
    fn quiet() -> Outcome {
        Outcome {
            prog: None,
            found: Vec::new(),
            mismatches: Vec::new(),
            unchecked: None,
        }
    }

    fn skipped(why: impl Into<String>) -> Outcome {
        Outcome {
            unchecked: Some(why.into()),
            ..Outcome::quiet()
        }
    }

    /// The warnings, rendered for the caller named `name`.
    fn warnings(&self, name: &str) -> Vec<Warning> {
        let Some(prog) = &self.prog else {
            return Vec::new();
        };
        let mut out: Vec<Warning> = self
            .found
            .iter()
            .map(|f| Warning {
                code: PRECONDITION.into(),
                message: claim(prog, name, f),
            })
            .collect();
        out.extend(self.mismatches.iter().map(|m| Warning {
            code: SMT_MISMATCH.into(),
            message: format!(
                "the solver says {}, but replayed in the interpreter `{name}` {}, so the SMT encoding is wrong (an alang bug); no warning given{}",
                claim(prog, name, &m.found),
                m.outcome,
                m.dump
            ),
        }));
        out
    }
}

/// `f`'s call site's path, under the caller's name `name`.
fn site_path(prog: &mono::Program, name: &str, site: usize) -> String {
    let rel = &prog.calls[site].path;
    if rel.is_empty() {
        name.to_string()
    } else {
        format!("{name}/{rel}")
    }
}

/// ``` `C` calls `callee` at PATH with (a₀, a₁), which `callee/ROW` rejects ```.
fn claim(prog: &mono::Program, name: &str, f: &Found) -> String {
    let call = &prog.calls[f.site];
    format!(
        "`{name}` calls `{}` at {} with ({}), which `{}/{}` rejects",
        call.callee,
        site_path(prog, name, f.site),
        f.args.join(", "),
        call.callee,
        call.requires[f.row].0
    )
}

/// `row`'s findings when they fit `prog` (every index in range), else `None`: a row from an
/// older layout is ignored.
fn cached_found(prog: &mono::Program, row: &PreconditionRecord) -> Option<Vec<Found>> {
    let found: Vec<Found> = serde_json::from_str(&row.warnings).ok()?;
    found
        .iter()
        .all(|f| {
            prog.calls
                .get(f.site)
                .is_some_and(|c| f.row < c.requires.len() && f.args.len() == c.args.len())
        })
        .then_some(found)
}

/// One caller member's checks: from its cached row, or from its queries (then cached when
/// every one was decided and every `sat` confirmed). A caller with no direct reference to a
/// callee with requires rows never builds a program; one with call sites outside the fragment
/// (mono declines it, or one of its divisions is not proved safe) is unchecked, with the why.
fn caller_checks(
    cb: &mut Codebase,
    cx: &EvalContext,
    pv: &mut Proving,
    name: &str,
    caller: MemberRef,
    cfg: &CheckConfig,
    deadline: Instant,
) -> Outcome {
    if !direct_requires(cb, caller) {
        return Outcome::quiet();
    }
    let mut rows = Rows {
        cb,
        caller,
        own: requires_named(cb, name),
    };
    let prog = match mono::definition(cb, caller, name, &mut rows) {
        Ok(prog) => prog,
        Err(mono::NotAttempted(why)) => return Outcome::skipped(why),
    };
    if prog.calls.is_empty() {
        return Outcome::quiet();
    }
    let key = key_of(&prog);
    // A store error reads as no row: checked again.
    if let Ok(Some(row)) = cb.precondition_check(caller, key)
        && let Some(found) = cached_found(&prog, &row)
    {
        return Outcome {
            prog: Some(prog),
            found,
            ..Outcome::quiet()
        };
    }
    let out_of_time = || {
        if halted(&cfg.trial) {
            Outcome::quiet()
        } else {
            Outcome::skipped(CALL_OUT_OF_TIME)
        }
    };
    // Past the deadline a caller is still looked up in the cache (above: mono only, no
    // solver), so that a cached one is never reported out of time.
    if stopped(deadline, &cfg.trial) {
        return out_of_time();
    }
    let enc = encode::encode(&prog, pv.prover.options());
    // A12: each query gets the per-property budget, capped by what the call has left.
    let budget = |pv: &Proving| {
        pv.prover
            .time()
            .min(deadline.saturating_duration_since(Instant::now()))
    };
    // A12: only a definition in V5's fragment, every division proved safe (a callee's under
    // its requires, A19).
    for o in query::definedness(&prog, &enc) {
        if stopped(deadline, &cfg.trial) {
            return out_of_time();
        }
        let b = budget(pv).min(OBLIGATION_CAP);
        let at = &prog.sites[o.site].path;
        let cause = match pv.prover.ask(&o.query, b).map(|r| r.answer) {
            Ok(Answer::Unsat) => continue,
            Ok(Answer::Sat) => String::new(),
            Ok(Answer::Timeout) => " (the solver ran out of time)".into(),
            Ok(Answer::Unknown(why)) => format!(" (the solver could not decide: {why})"),
            // No solver (`check.no_solver` says so), or halted.
            Ok(Answer::Cancelled) | Err(_) => return Outcome::quiet(),
        };
        return Outcome::skipped(format!("possible division by zero at {at}{cause}"));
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
    let mut outcome = Outcome::quiet();
    let mut complete = true;
    let mut quiet = false;
    'sites: for site in 0..prog.calls.len() {
        for row in 0..prog.calls[site].requires.len() {
            if stopped(deadline, &cfg.trial) {
                complete = false;
                quiet |= halted(&cfg.trial);
                outcome
                    .unchecked
                    .get_or_insert_with(|| CALL_OUT_OF_TIME.into());
                break 'sites;
            }
            let q = query::precondition(&prog, &enc, site, row);
            let b = budget(pv);
            let call = &prog.calls[site];
            // Only a lifted `letrec` member's calls are sites outside the caller's own body.
            debug_assert!(call.fun.is_none_or(|f| prog.funs[f].lifted.is_some()));
            let what = format!(
                "the call of `{}` against `{}/{}`",
                call.callee, call.callee, call.requires[row].0
            );
            let reply = match pv.prover.ask(&q, b) {
                Ok(r) => r,
                // No solver: `check.no_solver` says so.
                Err(_) => {
                    complete = false;
                    quiet = true;
                    break 'sites;
                }
            };
            let undecided = match reply.answer {
                Answer::Unsat => None,
                // LR1: posed over a local function's parameters, the model is not one of the
                // caller's inputs, so there is nothing to replay.
                Answer::Sat if call.fun.is_some() => Some(format!(
                    "{what} in a local function: an argument of that function may break the \
                     row, and it can't be replayed from `{name}`'s inputs"
                )),
                Answer::Sat => {
                    let values = reply.values.unwrap_or_default();
                    match job.replay(pv, site, row, &q, &values) {
                        Replayed::Confirmed(f) => {
                            outcome.found.push(f);
                            None
                        }
                        Replayed::Mismatch(m) => {
                            outcome.mismatches.push(m);
                            complete = false;
                            None
                        }
                        Replayed::Undecided(why) => Some(format!("{what}: {why}")),
                    }
                }
                Answer::Unknown(why) => Some(format!("the solver could not decide {what}: {why}")),
                Answer::Timeout => Some(format!("the solver ran out of time on {what}")),
                Answer::Cancelled => {
                    complete = false;
                    quiet = true;
                    break 'sites;
                }
            };
            if let Some(why) = undecided {
                complete = false;
                outcome.unchecked.get_or_insert(why);
            }
        }
    }
    if quiet {
        outcome.unchecked = None;
    }
    if complete
        && !pv.prover.sabotaged()
        && let Some(solver) = pv.prover.running_label().map(str::to_string)
        && let Ok(warnings) = serde_json::to_string(&outcome.found)
    {
        // A store error only loses the cache entry.
        let _ = cb.record_precondition_check(&PreconditionRecord {
            caller,
            key,
            solver,
            encoding: ENCODING_VERSION,
            warnings,
        });
    }
    outcome.prog = Some(prog);
    outcome
}

/// What replaying one `sat` model gave.
enum Replayed {
    /// The call is reached with its row false.
    Confirmed(Found),
    /// The interpreter disagrees.
    Mismatch(Mismatch),
    /// Nothing to say (a model that does not decode, a replay cut short or out of budget, an
    /// internal fault): why.
    Undecided(String),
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
    /// when it is false), run on the model's inputs, once they meet the caller's own requires.
    fn replay(
        &self,
        pv: &Proving,
        site: usize,
        row: usize,
        q: &Query,
        values: &[Sexp],
    ) -> Replayed {
        let call = &self.prog.calls[site];
        let row_fun = call.requires[row].1;
        let n = self.prog.params.len();
        if values.len() != n + call.args.len() {
            return Replayed::Undecided("the solver's model has the wrong shape".into());
        }
        let tys = self.prog.params.iter().chain(&call.args);
        let vals = match tys
            .zip(values)
            .map(|(t, v)| {
                decode::decode(self.prog, self.enc, t, v).and_then(|s| pv.names.to_val(&s))
            })
            .collect::<Result<Vec<Val>, String>>()
        {
            Ok(v) => v,
            Err(why) => return Replayed::Undecided(format!("its model does not decode: {why}")),
        };
        let (inputs, args) = vals.split_at(n);
        let found = Found {
            site,
            row,
            args: args.iter().map(Val::source).collect(),
        };
        let row_member = self.prog.funs[row_fun].member;
        let trial = match self.harness(call.node, row_member, inputs) {
            Ok(h) => h.run(inputs, Instant::now() + h.trial_timeout()),
            Err(ds) => {
                let why = ds
                    .first()
                    .map_or(String::new(), |d| format!("{}: {}", d.code, d.message));
                return Replayed::Undecided(format!("its replay did not lower ({why})"));
            }
        };
        let outcome = match trial {
            Trial::Fail(Some(f)) if f == format!("eval.panic: {PANIC}") => {
                return Replayed::Confirmed(found);
            }
            // Cut short, out of budget, or a checker bug: it says nothing (A12 follow-up).
            Trial::Budget(f) => return Replayed::Undecided(format!("its replay stopped ({f})")),
            Trial::Fail(Some(f)) if f.starts_with("internal") => {
                return Replayed::Undecided(format!("its replay failed ({f})"));
            }
            // The inputs fail the caller's own requires (A18): the call is never reached.
            Trial::Fail(None) => {
                return Replayed::Undecided("its model fails the caller's own requires".into());
            }
            Trial::Pass => "never reaches that call with the row false".to_string(),
            Trial::Fail(Some(f)) => format!("stops with {f}"),
        };
        let dump = pv.prover.dump_suffix(
            &site_path(self.prog, self.name, site),
            "a precondition model does not replay",
            q,
            values,
        );
        Replayed::Mismatch(Mismatch {
            found,
            outcome,
            dump,
        })
    }

    /// The caller lowered with the call at `node` replaced by
    /// `(if (ROW args…) CALL (panic "alang-precondition"))`, its own group's references made
    /// global, wrapped as `(fn (x…) (if OWN (let ((_ BODY)) true) false))` (`OWN`: its own
    /// requires rows on its inputs, A18; `true` without any), with the data groups `inputs`
    /// hold.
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
            let cond = apply(row_ref.clone(), args);
            // Core types are informational to the interpreter (`reference` instantiates every
            // callee at `Int` too), so the panic needs no instance at the call's result type.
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
        let n = self.prog.params.len();
        let mut own = Vec::new();
        for (at, f) in &self.prog.assumes {
            if at.is_none() {
                let vars = (0..n)
                    .map(|j| HCore::Var {
                        index: (n - 1 - j) as u32,
                        inst: Vec::new(),
                    })
                    .collect();
                own.push(apply(reference(self.cb, self.prog.funs[*f].member)?, vars));
            }
        }
        let body = wrap(guarded, n, own);
        let mut extra = Vec::new();
        for v in inputs {
            data_groups(v, &mut extra);
        }
        extra.sort();
        extra.dedup();
        // Models never hold a generate-via value: the prover declines opaque inputs (A4), and a
        // model of any other type is built from its constructors.
        let extra = Extra::data(extra);
        Harness::from_body(self.cb, self.cx, body, None, &extra, &self.cfg.trial)
    }
}

/// `f` applied to `args`, left to right.
fn apply(f: HCore, args: Vec<HCore>) -> HCore {
    args.into_iter()
        .fold(f, |f, a| HCore::App(Box::new(f), Box::new(a)))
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
        | HCore::Op { .. }
        | HCore::Hole { .. } => e.clone(),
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
        // Values in order, then the body: `preorder`'s order, so node indices agree.
        HCore::LetRec { binds, body } => {
            let binds = binds
                .iter()
                .map(|b| HRecBind {
                    tparams: b.tparams.clone(),
                    ty: b.ty.clone(),
                    value: *go(&b.value),
                })
                .collect();
            HCore::LetRec {
                binds,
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

/// `(fn (x…) (if OWN (let ((_ BODY)) true) false))` of a definition `(fn (x…) BODY)` with `n`
/// parameters, `OWN` the conjunction of `own` (conditions over the parameters); without any,
/// `(fn (x…) (let ((_ BODY)) true))`.
fn wrap(e: HCore, n: usize, own: Vec<HCore>) -> HCore {
    match e {
        HCore::Lam { param_ty, body } if n > 0 => HCore::Lam {
            param_ty,
            body: Box::new(wrap(*body, n - 1, own)),
        },
        body => {
            let run = HCore::Let {
                tparams: Vec::new(),
                value: Box::new(body),
                body: Box::new(HCore::Lit(Lit::Bool(true))),
            };
            own.into_iter().rev().fold(run, |then, c| {
                HCore::If(
                    Box::new(c),
                    Box::new(then),
                    Box::new(HCore::Lit(Lit::Bool(false))),
                )
            })
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    fn is_leaf(e: &HCore) -> bool {
        matches!(
            e,
            HCore::Lit(_)
                | HCore::Var { .. }
                | HCore::Ref { .. }
                | HCore::Builtin { .. }
                | HCore::Op { .. }
                | HCore::Hole { .. }
        )
    }

    /// `rebuild` counts nodes through a letrec as `preorder` does: the node of a preorder index
    /// inside the second member is the one replaced, and nothing else changes. The members are
    /// alike in shape, so a walk that counted them out of order would replace the first one's
    /// literal.
    #[test]
    fn rebuild_replaces_a_node_in_a_second_letrec_member_by_its_preorder_index() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def r (fn (a) (letrec ((f (fn (x) (+ x 1))) (g (fn (y) (+ y 2)))) (+ (f a) (g 3)))))",
        )
        .unwrap();
        let m = cb
            .current_member(alang_store::Kind::Term, "r")
            .unwrap()
            .unwrap();
        let body = cb.term_group(&m.hash).unwrap()[m.idx as usize].body.clone();
        let HCore::Lam { body: lr, .. } = &body else {
            panic!("{body:?}")
        };
        let HCore::LetRec { binds, .. } = &**lr else {
            panic!("{lr:?}")
        };
        let two = binds[1]
            .value
            .preorder()
            .into_iter()
            .find(|n| matches!(n, HCore::Lit(Lit::Int(2))))
            .unwrap();
        let before = body.preorder();
        let target = before.iter().position(|n| std::ptr::eq(*n, two)).unwrap() as u32;
        let mut at = 0;
        let out = rebuild(&body, &mut at, target, m.hash, &|_| {
            HCore::Lit(Lit::Int(99))
        });
        assert_eq!(at as usize, before.len());
        let after = out.preorder();
        assert_eq!(after.len(), before.len());
        for (i, (b, a)) in before.iter().zip(&after).enumerate() {
            if i == target as usize {
                assert_eq!(**a, HCore::Lit(Lit::Int(99)));
            } else if is_leaf(b) {
                assert_eq!(b, a, "node {i}");
            }
        }
        // The replacement sits in `g`'s value; `f`'s and the body are as they were.
        let HCore::Lam { body: lr2, .. } = &out else {
            panic!("{out:?}")
        };
        let HCore::LetRec {
            binds: binds2,
            body: body2,
        } = &**lr2
        else {
            panic!("{lr2:?}")
        };
        let HCore::LetRec { body: body1, .. } = &**lr else {
            unreachable!()
        };
        assert_eq!(binds2[0].value, binds[0].value);
        assert_eq!(body2, body1);
        assert!(
            binds2[1]
                .value
                .preorder()
                .iter()
                .any(|n| matches!(n, HCore::Lit(Lit::Int(99))))
        );
    }
}

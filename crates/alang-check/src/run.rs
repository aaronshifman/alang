//! Checking properties: choosing which to run, running them (remembered counterexamples first,
//! then generated inputs, then shrinking a failure), and caching the results.

use std::collections::BTreeSet;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use alang_interp::Config;
use alang_store::{
    Assumption, CheckRecord, Codebase, EvalContext, Hash, Implementation, Kind, LockState,
    MemberRef, PropInfo,
};
use alang_syntax::Diagnostic;
use alang_types::{Ty, ints, property_params, subst_gen};

use crate::deepen::{Deepened, deepen};
use crate::enumerate::Enumerator;
use crate::evidence::Evidence;
use crate::generate::{Gen, data_names};
use crate::harness::{Harness, Trial};
use crate::proofcache;
use crate::prove::{Attempt, Proof, ProofStatus, ProveConfig, Prover, inputs_text, proof_of};
use crate::rng::Rng;
use crate::shrink::shrink;
use crate::smtval::CtorNames;
use crate::vacuity::{precondition, unused_subject};
use crate::val::{Val, args_from_json, args_json};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Seed {
    /// From the property's and implementation's hashes: the same code, the same verdict.
    Derived,
    Fixed(u64),
    /// From the clock.
    Random,
}

#[derive(Debug, Clone)]
pub struct CheckConfig {
    pub trials: u32,
    /// Sizes grow linearly from 0 to this across the trials.
    pub max_size: u32,
    pub shrink_limit: u32,
    /// The wall-clock budget for the whole call; properties not reached are `Unchecked`.
    pub time: Duration,
    pub seed: Seed,
    /// Check every input up to a growing size (until the deadline) instead of random trials.
    /// A property without inputs still runs once. Deepening gets the first 3/4 of a property's
    /// time; if not even size 0 finishes by then, the rest goes to random trials.
    pub exhaustive: bool,
    /// Each trial's interpreter limits. A requested `trial.halt` ends the whole call early, as if
    /// its time ran out: what finished is reported and cached, the rest is `Unchecked`.
    pub trial: Config,
    /// Also try to prove each property with an SMT solver (V5, A16). `None` (the default)
    /// never starts a solver; cached proofs are shown either way.
    pub prove: Option<ProveConfig>,
}

impl Default for CheckConfig {
    fn default() -> Self {
        CheckConfig {
            trials: 100,
            max_size: 30,
            shrink_limit: 1000,
            time: Duration::from_secs(2),
            seed: Seed::Derived,
            exhaustive: false,
            trial: Config {
                max_steps: 1_000_000,
                timeout: Duration::from_secs(1),
                ..Config::default()
            },
            prove: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Passed,
    Failed,
    BudgetExceeded,
    Unimplemented,
    TypeMismatch,
    /// The implementation brings effects the property may not have (`spec.effectful_property`):
    /// reported without running it.
    Effectful,
    Unchecked,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Passed => "passed",
            Status::Failed => "failed",
            Status::BudgetExceeded => "budget_exceeded",
            Status::Unimplemented => "unimplemented",
            Status::TypeMismatch => "type_mismatch",
            Status::Effectful => "effectful",
            Status::Unchecked => "unchecked",
        }
    }

    fn parse(s: &str) -> Status {
        match s {
            "passed" => Status::Passed,
            "failed" => Status::Failed,
            "budget_exceeded" => Status::BudgetExceeded,
            "unimplemented" => Status::Unimplemented,
            "type_mismatch" => Status::TypeMismatch,
            "effectful" => Status::Effectful,
            _ => Status::Unchecked,
        }
    }
}

/// A non-failing finding about a property.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Warning {
    pub code: String,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckResult {
    /// `target/prop` or the law's name.
    pub property: String,
    pub status: Status,
    /// The shrunk inputs, as alang source.
    pub counterexample: Option<Vec<String>>,
    /// `code: message` of the fault or reason behind a failure.
    pub fault: Option<String>,
    pub seed: u64,
    /// Inputs tried, generated or (under `exhaustive`) enumerated, over every size; 0 when a
    /// remembered counterexample failed first.
    pub trials: u32,
    /// For a conditional property: the generated trials whose precondition was false.
    pub discarded: Option<u32>,
    pub warnings: Vec<Warning>,
    /// The property is locked and has moved since a human approved it.
    pub drifted: bool,
    /// How the verdict was reached; `None` when nothing ran (unchecked, unimplemented,
    /// type_mismatch, effectful, or a property that could not be lowered or generated).
    pub evidence: Option<Evidence>,
    /// The proof, or why there is none (A13): set when the evidence is `Proved`, and whenever
    /// `prove` was asked for and the property ran or has a cached record.
    pub proof: Option<Proof>,
}

/// Which properties a check covers. Only `Named` reaches properties inside mounted libraries:
/// `Stale`, `Touched` and `All` leave them out, since they are the library's own, read-only and
/// checked where it is built, and an image holds many (std).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Scope {
    /// Runs the properties without a cached result. Results known without a run (cached ones,
    /// `Unimplemented`, `TypeMismatch` and `Effectful`) are omitted; `todo` lists the last three.
    Stale,
    /// After a mutation of these names: runs what `Stale` runs, and also reports the results
    /// known without a run of each property whose owner (a spec's target, or the law) or own
    /// name is listed.
    Touched(Vec<String>),
    /// Every property outside mounted libraries: known results as they are, the rest run.
    All,
    /// A spec's properties (by the definition's name), one property (`target/prop`), or a law,
    /// library ones included; reported like `All`.
    Named(String),
}

pub(crate) fn result(
    p: &PropInfo,
    status: Status,
    fault: Option<String>,
    seed: u64,
    trials: u32,
) -> CheckResult {
    CheckResult {
        property: p.name.clone(),
        status,
        counterexample: None,
        fault,
        seed,
        trials,
        discarded: None,
        warnings: Vec::new(),
        drifted: false,
        evidence: None,
        proof: None,
    }
}

fn from_record(p: &PropInfo, r: &CheckRecord) -> CheckResult {
    CheckResult {
        property: p.name.clone(),
        status: Status::parse(&r.status),
        counterexample: r
            .counterexample
            .as_deref()
            .and_then(|s| serde_json::from_str(s).ok()),
        fault: r.fault.clone(),
        seed: r.seed,
        trials: r.trials,
        discarded: r.discarded,
        warnings: Vec::new(),
        drifted: false,
        // A failure that never ran (lowering, an ungeneratable input) has no evidence, as when
        // it was fresh.
        evidence: (r.status == "passed" || r.counterexample.is_some() || r.trials > 0)
            .then(|| record_evidence(r)),
        proof: None,
    }
}

pub(crate) fn to_record(
    p: &PropInfo,
    implementation: Option<MemberRef>,
    r: &CheckResult,
) -> CheckRecord {
    CheckRecord {
        prop: p.member,
        implementation,
        status: r.status.as_str().into(),
        trials: r.trials,
        seed: r.seed,
        counterexample: r
            .counterexample
            .as_ref()
            .map(|c| serde_json::to_string(c).unwrap_or_default()),
        fault: r.fault.clone(),
        discarded: r.discarded,
        evidence: r.evidence.unwrap_or(Evidence::Sampled).as_str().into(),
        bound: r.evidence.and_then(Evidence::bound),
        complete: r.evidence.is_some_and(Evidence::complete),
    }
}

/// Adds the warnings and lock drift that hold for `p` whatever the run did. An annotation that
/// cannot be worked out (a store error) is skipped: it never costs the result itself.
fn annotate(cb: &Codebase, p: &PropInfo, mut r: CheckResult) -> CheckResult {
    if let Some(t) = &p.target
        && let Ok(group) = cb.term_group(&p.member.hash)
        && group.get(p.member.idx as usize).is_some_and(unused_subject)
    {
        r.warnings.push(Warning {
            code: "check.vacuous".into(),
            message: format!(
                "`{}` never uses `{t}`, so no implementation of `{t}` can fail it",
                p.name
            ),
        });
    }
    if let Some(d) = r.discarded
        && r.trials > 0
    {
        let held = r.trials.saturating_sub(d);
        if held * 20 < r.trials {
            r.warnings.push(Warning {
                code: "check.vacuous".into(),
                message: format!(
                    "`{}`'s precondition held in {held} of {} trials, so its body was hardly tested",
                    p.name, r.trials
                ),
            });
        }
    }
    r.drifted = matches!(cb.lock_state(p.kind, &p.name), Ok(Some(LockState::Drifted)));
    r
}

/// FNV-1a over the members' hashes and indices.
fn derived_seed(prop: MemberRef, implementation: Option<MemberRef>) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |bytes: &[u8]| {
        for b in bytes {
            h ^= *b as u64;
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    };
    eat(&prop.hash.0);
    eat(&prop.idx.to_le_bytes());
    if let Some(m) = implementation {
        eat(&m.hash.0);
        eat(&m.idx.to_le_bytes());
    }
    h
}

fn random_seed() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos() as u64)
}

/// What `p` is run against, or the verdict that needs no run: `Unimplemented`, `TypeMismatch`
/// or `Effectful`. Those depend on the spec's declared type or the implementation's rows, which
/// a property's hash does not (its type variables are tested at `Int`), so they are never cached.
pub(crate) fn runnable(
    p: &PropInfo,
    imp: &Implementation,
) -> Result<Option<MemberRef>, CheckResult> {
    match imp {
        Implementation::Law => Ok(None),
        Implementation::Term(m) => Ok(Some(*m)),
        Implementation::Missing => Err(result(p, Status::Unimplemented, None, 0, 0)),
        Implementation::Mismatch {
            expected, actual, ..
        } => Err(result(
            p,
            Status::TypeMismatch,
            Some(format!(
                "spec.type_mismatch: the spec wants {expected}, but the definition has type {actual}"
            )),
            0,
            0,
        )),
        Implementation::Effectful { reason, .. } => {
            Err(result(p, Status::Effectful, Some(reason.clone()), 0, 0))
        }
    }
}

/// The cached result of running `p` against `implementation`. A record of a verdict that
/// needs no run (written by an older version) is ignored: it may be stale.
fn cached_run(
    cb: &Codebase,
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<Option<CheckRecord>, Diagnostic> {
    Ok(cb.check_record(p.member, implementation)?.filter(|r| {
        r.status != "unimplemented" && r.status != "type_mismatch" && r.status != "effectful"
    }))
}

/// Whether `p`'s owner (a spec's target, or the law) or `p` itself has a stored todo entry, so
/// its member is stale.
fn needs_work(cb: &Codebase, p: &PropInfo) -> Result<bool, Diagnostic> {
    Ok(match &p.target {
        Some(t) => cb.in_stored_todo(Kind::Term, t)? || cb.in_stored_todo(p.kind, &p.name)?,
        None => cb.in_stored_todo(p.kind, &p.name)?,
    })
}

/// Each property with what it is checked against, or `None` when it needs work first (see
/// [`needs_work`]). The view is loaded once for them all.
fn with_implementations<'a>(
    cb: &Codebase,
    props: &'a [PropInfo],
) -> Result<Vec<(&'a PropInfo, Option<Implementation>)>, Diagnostic> {
    let mut ready = Vec::new();
    let mut flags = Vec::new();
    for p in props {
        let work = needs_work(cb, p)?;
        if !work {
            ready.push(p.clone());
        }
        flags.push(work);
    }
    let mut imps = cb.implementations(&ready)?.into_iter();
    Ok(props
        .iter()
        .zip(flags)
        .map(|(p, work)| (p, if work { None } else { imps.next() }))
        .collect())
}

fn select(cb: &Codebase, scope: &Scope) -> Result<Vec<PropInfo>, Diagnostic> {
    let props = cb.props()?;
    let Scope::Named(n) = scope else {
        let mounted = cb.mounted()?;
        return Ok(props
            .into_iter()
            .filter(|p| !mounted(p.target.as_deref().unwrap_or(&p.name)))
            .collect());
    };
    let chosen: Vec<PropInfo> = props
        .into_iter()
        .filter(|p| &p.name == n || p.target.as_deref() == Some(n))
        .collect();
    if chosen.is_empty() {
        return Err(Diagnostic::new(
            "store.not_found",
            format!("`{n}` has no spec and is not a law or a property"),
        )
        .hint("`ls` lists properties (`name/prop`) and laws"));
    }
    Ok(chosen)
}

impl Scope {
    /// `Touched` for the names a mutation bound, given with their kinds: a spec row
    /// `target/prop` also touches `target`.
    pub fn touched<S: Into<String>>(names: impl IntoIterator<Item = (Kind, S)>) -> Scope {
        let mut out: Vec<String> = Vec::new();
        for (kind, name) in names {
            let name = name.into();
            if kind == Kind::Spec
                && let Some((target, _)) = name.rsplit_once('/')
            {
                out.push(target.to_string());
            }
            out.push(name);
        }
        out.sort();
        out.dedup();
        Scope::Touched(out)
    }
}

/// Whether `scope` reports a result of `p` known without running it (a cached result, or
/// `Unimplemented`/`TypeMismatch`/`Effectful`), rather than omitting it.
fn reports_known(scope: &Scope, p: &PropInfo) -> bool {
    match scope {
        Scope::Stale => false,
        Scope::Touched(names) => names
            .iter()
            .any(|n| *n == p.name || p.target.as_deref() == Some(n.as_str())),
        Scope::All | Scope::Named(_) => true,
    }
}

const NEEDS_WORK: &str = "it needs work first; see todo";

/// Whether `r` is a verdict worth caching. `Unchecked` is not one; neither is a wall-clock
/// timeout (not deterministic), a cancellation, or an `internal` fault (a checker bug, not a
/// verdict).
pub(crate) fn recordable(r: &CheckResult) -> bool {
    r.status != Status::Unchecked
        && !r.fault.as_deref().is_some_and(|f| {
            f.starts_with("eval.timeout")
                || f.starts_with("eval.cancelled")
                || f.starts_with("internal")
        })
}

fn record_evidence(r: &CheckRecord) -> Evidence {
    Evidence::from_parts(&r.evidence, r.bound, r.complete)
}

/// Whether a cached pass with evidence `e` is as strong as an exhaustive check can make it: a
/// complete enumeration, or an example (one run is all there is). An `example` row is trusted
/// only if `p` really has no real inputs, so a mislabelled row is re-run.
fn settled(cb: &Codebase, cx: &EvalContext, p: &PropInfo, e: Evidence) -> Result<bool, Diagnostic> {
    Ok(match e {
        Evidence::Exhaustive { complete, .. } => complete,
        Evidence::Proved => true,
        Evidence::Example => {
            param_types(cb, cx, p)?.is_some_and(|tys| tys.iter().all(|t| *t == Ty::unit()))
        }
        Evidence::Sampled => false,
    })
}

/// Whether `p`, with the cached result `cached`, runs now: when there is no cached result, a
/// seed is given, or the cached pass is weaker than this check could make it. The parameter
/// types (for an example's single trial) are only looked up when that might be so. A pass
/// with a valid proof (`proved`) needs no run.
fn needs_run(
    cb: &Codebase,
    cx: &EvalContext,
    p: &PropInfo,
    cfg: &CheckConfig,
    cached: &Option<CheckRecord>,
    proved: bool,
) -> Result<bool, Diagnostic> {
    let Some(r) = cached else {
        return Ok(true);
    };
    if cfg.seed != Seed::Derived {
        return Ok(true);
    }
    if r.status != "passed" || proved {
        return Ok(false);
    }
    let e = record_evidence(r);
    if cfg.exhaustive {
        return Ok(!settled(cb, cx, p, e)?);
    }
    Ok(match e {
        // Random trials cannot add to an exhaustive (or proved) pass.
        Evidence::Exhaustive { .. } | Evidence::Proved => false,
        // A pass with fewer trials than a full check runs now is re-run.
        _ if r.trials < cfg.trials => match param_types(cb, cx, p)? {
            Some(tys) => r.trials < trials_for(&tys, cfg),
            None => true,
        },
        _ => false,
    })
}

/// Whether `r` is a pass weaker than the cached pass `c`, which then stays (and is reported).
fn weaker(r: &CheckResult, c: &CheckRecord) -> bool {
    r.status == Status::Passed
        && c.status == "passed"
        && record_evidence(c).strength() > r.evidence.unwrap_or(Evidence::Sampled).strength()
}

/// A deadline for one of `left` properties still to run before `deadline`: an equal share of
/// what is left. Time it does not use passes to the next.
fn share(deadline: Instant, left: usize) -> Instant {
    let now = Instant::now();
    let left = u32::try_from(left).unwrap_or(u32::MAX).max(1);
    now + deadline.saturating_duration_since(now) / left
}

/// The status and fault of a trial that did not pass.
pub(crate) fn verdict(t: Trial) -> (Status, Option<String>) {
    match t {
        Trial::Fail(f) => (Status::Failed, f),
        Trial::Budget(f) => (Status::BudgetExceeded, Some(f)),
        Trial::Pass => (Status::Failed, None),
    }
}

/// Checks the properties in `scope`, running those whose cached result is missing, or passed
/// with fewer trials, or (under `exhaustive`) passed short of an example or a complete
/// enumeration, or when a seed is given; and records what ran. A pass weaker than the cached
/// pass is not recorded: the cached one is kept and reported.
///
/// A requested `cfg.trial.halt` ends the call early, as if its time ran out: the properties
/// that finished are reported and recorded, the rest are `Unchecked`, and a trial the halt cut
/// short is never a failure.
///
/// A record is keyed by the property and implementation members only, not by `cfg.trial`'s
/// interpreter limits: a result found under one step limit is reused under another.
///
/// A pass with a valid cached proof shows as `proved`, with no solver (A15). With `cfg.prove`,
/// each property without one is also proved (A16): the whole call runs on an
/// [`alang_smt::STACK`]-sized thread, with one solver started when first needed.
pub fn check(
    cb: &mut Codebase,
    scope: &Scope,
    cfg: &CheckConfig,
) -> Result<Vec<CheckResult>, Diagnostic> {
    match &cfg.prove {
        None => check_with(cb, scope, cfg, None),
        Some(pc) => {
            let pc = pc.clone();
            alang_smt::on_stack(move || check_with(cb, scope, cfg, Some(Prover::new(pc))))
        }
    }
}

/// One `check` call's proving: its solver, and the constructor names its models are read with.
struct Proving {
    prover: Prover,
    names: CtorNames,
}

fn check_with(
    cb: &mut Codebase,
    scope: &Scope,
    cfg: &CheckConfig,
    prover: Option<Prover>,
) -> Result<Vec<CheckResult>, Diagnostic> {
    let deadline = Instant::now() + cfg.time;
    let selected = select(cb, scope)?;
    let cx = cb.eval_context()?;
    let active = proofcache::active(cb)?;
    let mut proving = prover.map(|prover| Proving {
        prover,
        names: CtorNames::new(&cx),
    });
    /// What is done with one property: a result known without a run, nothing, or a run (a
    /// sampling run when `sample`, else the cached record; then an attempt, with `prove`).
    enum Plan<'a> {
        Known(CheckResult),
        Skip,
        Run {
            p: &'a PropInfo,
            implementation: Option<MemberRef>,
            cached: Option<CheckRecord>,
            sample: bool,
            /// A valid proof by another solver than the running one: proved again, and
            /// forgotten if that fails (A15).
            relabel: bool,
        },
    }
    let mut plan = Vec::new();
    for (p, imp) in with_implementations(cb, &selected)? {
        let Some(imp) = imp else {
            plan.push(Plan::Known(annotate(
                cb,
                p,
                result(p, Status::Unchecked, Some(NEEDS_WORK.into()), 0, 0),
            )));
            continue;
        };
        let implementation = match runnable(p, &imp) {
            Ok(m) => m,
            Err(r) => {
                plan.push(if reports_known(scope, p) {
                    Plan::Known(annotate(cb, p, r))
                } else {
                    Plan::Skip
                });
                continue;
            }
        };
        let cached = cached_run(cb, p, implementation)?;
        let proof = proofcache::valid(cb, &active, p, implementation)?;
        let relabel = match (&proof, &mut proving) {
            (Some(row), Some(pv)) => pv
                .prover
                .label()
                .is_some_and(|l| row.solver.as_deref() != Some(l.as_str())),
            _ => false,
        };
        let proved = proof.is_some() && !relabel;
        let sample = needs_run(cb, &cx, p, cfg, &cached, proved)?;
        // With `prove`, a property without a valid proof is attempted even when its cached
        // record needs no run: one the scope reports, or one an attempt could change.
        let attempt = proving.is_some()
            && !proved
            && (reports_known(scope, p)
                || cached.as_ref().is_some_and(|c| {
                    c.status == "passed" || (c.status == "failed" && c.fault.is_none())
                }));
        plan.push(if sample || attempt {
            Plan::Run {
                p,
                implementation,
                cached,
                sample,
                relabel,
            }
        } else {
            match &cached {
                Some(r) if reports_known(scope, p) => {
                    let r = shown(cb, &active, p, implementation, from_record(p, r))?;
                    Plan::Known(annotate(cb, p, r))
                }
                _ => Plan::Skip,
            }
        });
    }
    // Under `exhaustive`, deepening runs until its deadline, so the time is shared among the
    // properties that are sampled.
    let mut left = plan
        .iter()
        .filter(|w| matches!(w, Plan::Run { sample: true, .. }))
        .count();
    let mut out = Vec::new();
    for work in plan {
        let (p, implementation, cached, sample, relabel) = match work {
            Plan::Known(r) => {
                out.push(r);
                continue;
            }
            Plan::Skip => continue,
            Plan::Run {
                p,
                implementation,
                cached,
                sample,
                relabel,
            } => (p, implementation, cached, sample, relabel),
        };
        let r = if sample {
            let until = if cfg.exhaustive {
                share(deadline, left)
            } else {
                deadline
            };
            left -= 1;
            let r = if stopped(deadline, &cfg.trial) {
                result(p, Status::Unchecked, None, 0, 0)
            } else {
                run_prop(cb, &cx, p, implementation, cfg, until)?
            };
            // The strongest evidence is what is kept and shown.
            match cached.as_ref().filter(|c| weaker(&r, c)) {
                Some(c) => from_record(p, c),
                None => {
                    if recordable(&r) {
                        cb.record_check(&to_record(p, implementation, &r))?;
                    }
                    r
                }
            }
        } else {
            match &cached {
                Some(c) => from_record(p, c),
                None => result(p, Status::Unchecked, None, 0, 0),
            }
        };
        let r = match &mut proving {
            Some(pv) => {
                let job = Attempting {
                    cx: &cx,
                    p,
                    implementation,
                    cfg,
                    deadline,
                    relabel,
                };
                job.prove(cb, pv, r)?
            }
            None => r,
        };
        let r = shown(cb, &active, p, implementation, r)?;
        out.push(annotate(cb, p, r));
    }
    Ok(out)
}

const SMT_MISMATCH: &str = "check.smt_mismatch";

/// A result's proof field when there is no attempt to report: `status`, for `reason`.
fn unproved(status: ProofStatus, reason: impl Into<String>) -> Proof {
    Proof {
        status,
        method: None,
        solver: None,
        assumptions: Vec::new(),
        reason: Some(reason.into()),
    }
}

/// One property's attempt within a `check` call.
struct Attempting<'a> {
    cx: &'a EvalContext,
    p: &'a PropInfo,
    implementation: Option<MemberRef>,
    cfg: &'a CheckConfig,
    deadline: Instant,
    relabel: bool,
}

impl Attempting<'_> {
    /// A16: proves the property after sampling (or its cached record) gave `r`, and combines
    /// the two. A refutation of a pass makes it a failure, recorded as sampling's would be; a
    /// proof is recorded; a mismatch keeps `r`'s verdict, with a warning.
    fn prove(
        &self,
        cb: &mut Codebase,
        pv: &mut Proving,
        mut r: CheckResult,
    ) -> Result<CheckResult, Diagnostic> {
        let Attempting {
            cx,
            p,
            implementation,
            cfg,
            deadline,
            ..
        } = *self;
        let false_failure = r.status == Status::Failed && r.fault.is_none();
        match r.status {
            Status::Passed => {}
            Status::Failed if false_failure => {}
            Status::Failed | Status::BudgetExceeded => {
                let why = "it fails when run";
                return self.finish(cb, r, unproved(ProofStatus::NotAttempted, why));
            }
            _ => return Ok(r),
        }
        let Some(tys) = param_types(cb, cx, p)? else {
            let why = "its types are out of date; see `todo`";
            return self.finish(cb, r, unproved(ProofStatus::NotAttempted, why));
        };
        let extra = extra_data(cx, &tys);
        let Ok(harness) = Harness::new(cb, cx, p.member, implementation, &extra, &cfg.trial) else {
            let why = "it fails when run";
            return self.finish(cb, r, unproved(ProofStatus::NotAttempted, why));
        };
        let a = pv
            .prover
            .attempt(cb, &pv.names, p, implementation, &harness, deadline);
        let mut proof = proof_of(&a, pv.prover.running_label());
        match a {
            Attempt::Proved {
                method,
                solver,
                assumed,
                query,
            } => {
                if false_failure {
                    // A16/A18: a proof of a property that a concrete input fails.
                    let inputs = r.counterexample.clone().unwrap_or_default();
                    let m = pv.prover.contradiction(cb, p, &inputs, &query);
                    proof = Proof {
                        solver: Some(solver),
                        ..unproved(ProofStatus::Unknown, m.clone())
                    };
                    mismatch(&mut r, m);
                    cb.forget_proof(p.member, implementation)?;
                } else {
                    proofcache::store(cb, p, implementation, &method, &solver, &assumed)?;
                }
            }
            Attempt::Refuted { args, trial } if !false_failure => {
                let g = Gen::new(cx.env(), cx.resolver(), &tys);
                let (small, last) = shrink_failure(&g, &tys, &harness, args, trial, cfg, deadline);
                let (status, fault) = verdict(last);
                cb.remember_counterexample(p.member, &args_json(&small))?;
                // Seed, trials, discards and evidence stay sampling's (A16).
                r.status = status;
                r.fault = fault;
                r.counterexample = Some(small.iter().map(Val::source).collect());
                if recordable(&r) {
                    cb.record_check(&to_record(p, implementation, &r))?;
                }
            }
            Attempt::Mismatch(m) => mismatch(&mut r, m),
            _ => {}
        }
        self.finish(cb, r, proof)
    }

    /// `r` with `proof`; a relabelled proof that was not proved again is forgotten (A15).
    fn finish(
        &self,
        cb: &mut Codebase,
        mut r: CheckResult,
        proof: Proof,
    ) -> Result<CheckResult, Diagnostic> {
        if self.relabel && proof.status != ProofStatus::Proved {
            cb.forget_proof(self.p.member, self.implementation)?;
        }
        r.proof = Some(proof);
        Ok(r)
    }
}

/// Adds the mismatch warning `m` (A18) to `r`.
fn mismatch(r: &mut CheckResult, m: String) {
    r.warnings.push(Warning {
        code: SMT_MISMATCH.into(),
        message: m,
    });
}

/// `r` with its valid cached proof (see [`with_proof`]); a contradicted proof is forgotten.
fn shown(
    cb: &mut Codebase,
    active: &[Assumption],
    p: &PropInfo,
    implementation: Option<MemberRef>,
    r: CheckResult,
) -> Result<CheckResult, Diagnostic> {
    let (r, contradicted) = with_proof(cb, active, p, implementation, r)?;
    if contradicted {
        cb.forget_proof(p.member, implementation)?;
    }
    Ok(r)
}

/// `r` with the valid cached proof of `p` against `implementation`, if any (A16): a pass is
/// `proved`, with the proof's details. A `false` failure contradicts the proof: it gets a
/// mismatch warning and an `unknown` proof, and `true` says the row should be forgotten.
fn with_proof(
    cb: &Codebase,
    active: &[Assumption],
    p: &PropInfo,
    implementation: Option<MemberRef>,
    mut r: CheckResult,
) -> Result<(CheckResult, bool), Diagnostic> {
    let false_failure = r.status == Status::Failed && r.fault.is_none();
    if r.status != Status::Passed && !false_failure {
        return Ok((r, false));
    }
    let Some(proof) = proofcache::valid(cb, active, p, implementation)? else {
        return Ok((r, false));
    };
    if !false_failure {
        r.evidence = Some(Evidence::Proved);
        r.proof = Some(proof);
        return Ok((r, false));
    }
    let inputs = r.counterexample.clone().unwrap_or_default();
    let m = format!(
        "a cached proof ({} with {}) says it holds, but it is false when run at ({}), so the SMT encoding is wrong (an alang bug); proof abandoned",
        proof.method.as_deref().unwrap_or("smt"),
        proof.solver.as_deref().unwrap_or("a solver"),
        inputs_text(cb, p, &inputs)
    );
    r.proof = Some(Proof {
        solver: proof.solver,
        ..unproved(ProofStatus::Unknown, m.clone())
    });
    mismatch(&mut r, m);
    Ok((r, true))
}

/// The cached results for `name` (a spec's definition, a property or a law), without running
/// anything: `Unchecked` where there is none, or where its owner needs work first. A pass with
/// a valid cached proof is `proved`.
pub fn cached(cb: &Codebase, name: &str) -> Result<Vec<CheckResult>, Diagnostic> {
    known(cb, &select(cb, &Scope::Named(name.to_string()))?)
}

/// The cached results of every property, without running anything (see [`cached`]).
pub fn cached_all(cb: &Codebase) -> Result<Vec<CheckResult>, Diagnostic> {
    known(cb, &cb.props()?)
}

fn known(cb: &Codebase, selected: &[PropInfo]) -> Result<Vec<CheckResult>, Diagnostic> {
    let active = proofcache::active(cb)?;
    let mut out = Vec::new();
    for (p, imp) in with_implementations(cb, selected)? {
        let Some(imp) = imp else {
            out.push(annotate(
                cb,
                p,
                result(p, Status::Unchecked, Some(NEEDS_WORK.into()), 0, 0),
            ));
            continue;
        };
        let implementation = match runnable(p, &imp) {
            Ok(m) => m,
            Err(r) => {
                out.push(annotate(cb, p, r));
                continue;
            }
        };
        let r = match cached_run(cb, p, implementation)? {
            Some(r) => from_record(p, &r),
            None => result(p, Status::Unchecked, None, 0, 0),
        };
        // Read-only: a contradicted proof is reported but not forgotten here.
        let (r, _) = with_proof(cb, &active, p, implementation, r)?;
        out.push(annotate(cb, p, r));
    }
    Ok(out)
}

/// The fault code of a trial's fault: the text before the first `:`.
fn code(f: &str) -> &str {
    f.split(':').next().unwrap_or(f)
}

/// Whether the call was asked to stop (`trial.halt`, an MCP cancellation). A halt is the
/// deadline arriving early: wherever a check stops at its deadline, it stops at a halt too.
pub(crate) fn halted(trial: &Config) -> bool {
    trial.halt.as_ref().is_some_and(|h| h.is_requested())
}

/// Whether work due by `deadline` must stop: the deadline passed, or the call was halted.
pub(crate) fn stopped(deadline: Instant, trial: &Config) -> bool {
    Instant::now() >= deadline || halted(trial)
}

/// Whether a trial's fault `f` only says the trial was cut short: cancelled, or timed out once
/// `at` has passed (a timeout before then is the property's own).
fn cut_short(f: &str, at: Instant) -> bool {
    code(f) == "eval.cancelled" || (code(f) == "eval.timeout" && Instant::now() >= at)
}

/// The types `p`'s inputs are generated at (type variables at `Int`), or `None` when its types
/// are out of date.
pub(crate) fn param_types(
    cb: &Codebase,
    cx: &EvalContext,
    p: &PropInfo,
) -> Result<Option<Vec<Ty>>, Diagnostic> {
    let def = cb
        .term_group(&p.member.hash)?
        .into_iter()
        .nth(p.member.idx as usize)
        .ok_or_else(|| Diagnostic::new("internal", "a property member is missing"))?;
    let Some(scheme) = cx.scheme_of(&def, p.member.hash) else {
        return Ok(None);
    };
    let ty = subst_gen(&scheme.ty, &vec![Ty::int(); scheme.vars.len()]);
    Ok(Some(
        property_params(&ty, p.target.is_some())
            .ok_or_else(|| Diagnostic::new("internal", "a stored property does not return Bool"))?
            .iter()
            .map(ints)
            .collect(),
    ))
}

/// The data groups a harness for inputs of types `tys` is lowered with, so that every
/// constructor an input can hold is in the program.
pub(crate) fn extra_data(cx: &EvalContext, tys: &[Ty]) -> Vec<Hash> {
    let mut names = BTreeSet::new();
    for t in tys {
        data_names(cx.env(), t, &mut names);
    }
    names
        .iter()
        .filter_map(|n| cx.resolver().data(n).map(|(h, _)| h))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// The trials a full check of a property with inputs `tys` runs. A property without real
/// inputs (none, or only `unit`) is an example: it runs once.
fn trials_for(tys: &[Ty], cfg: &CheckConfig) -> u32 {
    if tys.iter().all(|t| *t == Ty::unit()) {
        1
    } else {
        cfg.trials.max(1)
    }
}

fn run_prop(
    cb: &mut Codebase,
    cx: &EvalContext,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    cfg: &CheckConfig,
    deadline: Instant,
) -> Result<CheckResult, Diagnostic> {
    let Some(tys) = param_types(cb, cx, p)? else {
        return Ok(result(
            p,
            Status::Unchecked,
            Some("its types are out of date; see `todo`".into()),
            0,
            0,
        ));
    };
    let g = Gen::new(cx.env(), cx.resolver(), &tys);
    let extra = extra_data(cx, &tys);
    let seed = match cfg.seed {
        Seed::Derived => derived_seed(p.member, implementation),
        Seed::Fixed(s) => s,
        Seed::Random => random_seed(),
    };
    // Lowering may evaluate (expansions), so it too stops at the call's deadline.
    let lower_cfg = Config {
        timeout: cfg
            .trial
            .timeout
            .min(deadline.saturating_duration_since(Instant::now())),
        ..cfg.trial.clone()
    };
    let harness = match Harness::new(cb, cx, p.member, implementation, &extra, &lower_cfg) {
        Ok(h) => h,
        Err(ds) => {
            let fault = ds.first().map(|d| format!("{}: {}", d.code, d.message));
            // Cut short by the deadline or a halt: it says nothing about the property.
            if fault.as_deref().is_some_and(|f| cut_short(f, deadline)) {
                return Ok(result(p, Status::Unchecked, None, seed, 0));
            }
            return Ok(result(p, Status::Failed, fault, seed, 0));
        }
    };
    // For a conditional property, a second harness computing only its precondition, to count
    // the passing trials that held only because the precondition was false.
    let pre = cb
        .term_group(&p.member.hash)?
        .get(p.member.idx as usize)
        .and_then(precondition)
        .and_then(|d| Harness::from_body(cb, cx, d.body, implementation, &extra, &lower_cfg).ok());
    let mut discarded = 0u32;
    let unchecked = || result(p, Status::Unchecked, None, seed, 0);
    // A trial cut short by a deadline (`at`) or a halt says nothing about the property.
    let cut = |t: &Trial, at: Instant| matches!(t, Trial::Budget(f) if cut_short(f, at));
    let out_of_time = |t: &Trial| cut(t, deadline);
    let trials = trials_for(&tys, cfg);
    // A property without real inputs is an example: one run is all there is.
    let example = trials == 1 && tys.iter().all(|t| *t == Ty::unit());
    let sampled = if example {
        Evidence::Example
    } else {
        Evidence::Sampled
    };
    let mut failure: Option<(Vec<Val>, Trial)> = None;
    for args in cb
        .counterexamples(p.member)?
        .iter()
        .filter_map(|s| args_from_json(s))
        .filter(|a| a.len() == tys.len())
    {
        if stopped(deadline, &cfg.trial) {
            return Ok(unchecked());
        }
        let t = harness.run(&args, deadline);
        if out_of_time(&t) {
            return Ok(unchecked());
        }
        if t != Trial::Pass {
            failure = Some((args, t));
            break;
        }
    }
    // Remembered counterexamples ran first, so a known failure is never hidden behind a
    // bounded pass. Enumeration does not depend on the seed: exhaustive results have seed 0.
    if failure.is_none() && cfg.exhaustive && !example {
        // Deepening gets the first 3/4 of the time, so that if not even size 0 finishes, the
        // rest is left for random trials.
        let now = Instant::now();
        let deepen_until = now + deadline.saturating_duration_since(now) * 3 / 4;
        let en = Enumerator::new(&g);
        // Discards are counted over the enumerated inputs, as over random ones.
        let outcome = deepen(&en, &tys, deepen_until, &mut |args| {
            let t = harness.run(args, deepen_until);
            if cut(&t, deepen_until) {
                return None;
            }
            // A cut precondition run cuts the trial too, so `discarded` is never undercounted.
            if t == Trial::Pass
                && let Some(pre) = &pre
            {
                match pre.run(args, deepen_until) {
                    Trial::Fail(None) => discarded += 1,
                    pt if cut(&pt, deepen_until) => return None,
                    _ => {}
                }
            }
            Some(t)
        });
        match outcome {
            Deepened::Passed {
                bound,
                complete,
                trials,
            } => {
                let mut r = result(p, Status::Passed, None, 0, trials);
                r.discarded = pre.as_ref().map(|_| discarded);
                r.evidence = Some(Evidence::Exhaustive { bound, complete });
                return Ok(r);
            }
            // Already one of the smallest failing inputs, so it is not shrunk.
            Deepened::Failed {
                args,
                trial,
                bound,
                trials,
            } => {
                cb.remember_counterexample(p.member, &args_json(&args))?;
                let (status, fault) = verdict(trial);
                let mut r = result(p, status, fault, 0, trials);
                r.counterexample = Some(args.iter().map(Val::source).collect());
                r.discarded = pre.as_ref().map(|_| discarded);
                r.evidence = Some(Evidence::Exhaustive {
                    bound,
                    complete: false,
                });
                return Ok(r);
            }
            Deepened::Ungeneratable(why) => {
                return Ok(result(
                    p,
                    Status::Failed,
                    Some(format!("check.ungeneratable: {why}")),
                    0,
                    0,
                ));
            }
            // Not even size 0 finished: check by sampling, as without `exhaustive`, counting
            // discards afresh.
            Deepened::NoBound => discarded = 0,
        }
    }
    let mut rng = Rng::new(seed);
    let mut ran = 0;
    if failure.is_none() {
        for i in 0..trials {
            if stopped(deadline, &cfg.trial) {
                return Ok(unchecked());
            }
            let size = if trials == 1 {
                cfg.max_size
            } else {
                (u64::from(i) * u64::from(cfg.max_size) / u64::from(trials - 1)) as u32
            };
            let args = match tys
                .iter()
                .map(|t| g.value(&mut rng, t, size))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(a) => a,
                Err(why) => {
                    return Ok(result(
                        p,
                        Status::Failed,
                        Some(format!("check.ungeneratable: {why}")),
                        seed,
                        ran,
                    ));
                }
            };
            ran += 1;
            let t = harness.run(&args, deadline);
            if out_of_time(&t) {
                return Ok(unchecked());
            }
            // A cut precondition run cuts the trial too, so `discarded` is never undercounted.
            if t == Trial::Pass
                && let Some(pre) = &pre
            {
                match pre.run(&args, deadline) {
                    Trial::Fail(None) => discarded += 1,
                    pt if out_of_time(&pt) => return Ok(unchecked()),
                    _ => {}
                }
            }
            if t != Trial::Pass {
                failure = Some((args, t));
                break;
            }
        }
    }
    let Some((args, first)) = failure else {
        let mut r = result(p, Status::Passed, None, seed, trials);
        r.discarded = pre.as_ref().map(|_| discarded);
        r.evidence = Some(sampled);
        return Ok(r);
    };
    let (small, last) = shrink_failure(&g, &tys, &harness, args, first, cfg, deadline);
    let (status, fault) = verdict(last);
    cb.remember_counterexample(p.member, &args_json(&small))?;
    Ok(CheckResult {
        property: p.name.clone(),
        status,
        counterexample: Some(small.iter().map(Val::source).collect()),
        fault,
        seed,
        trials: ran,
        discarded: pre.as_ref().map(|_| discarded),
        warnings: Vec::new(),
        drifted: false,
        evidence: Some(sampled),
        proof: None,
    })
}

/// Shrinks the failing input `args`, whose run gave `first`, within `cfg.shrink_limit` tries
/// and before `deadline`: the smallest failing input found, and its trial.
///
/// Each try of a budget failure costs a whole budget, so it is reported as found. Otherwise a
/// candidate is accepted only if it fails the same way: `false` for `false`, or the same fault
/// code. Once the deadline passes or a halt comes (between candidates, or cutting one off),
/// shrinking stops: every accepted run finished, so the input shrunk so far is a valid failure.
pub(crate) fn shrink_failure(
    g: &Gen,
    tys: &[Ty],
    harness: &Harness,
    args: Vec<Val>,
    first: Trial,
    cfg: &CheckConfig,
    deadline: Instant,
) -> (Vec<Val>, Trial) {
    if matches!(first, Trial::Budget(_)) {
        return (args, first);
    }
    let want = match &first {
        Trial::Fail(Some(f)) => Some(code(f).to_string()),
        _ => None,
    };
    let mut last = first;
    let small = shrink(g, tys, args, cfg.shrink_limit, &mut |a| {
        if stopped(deadline, &cfg.trial) {
            return false;
        }
        let t = harness.run(a, deadline);
        let ok = match (&t, &want) {
            (Trial::Fail(None), None) => true,
            (Trial::Fail(Some(f)), Some(w)) => code(f) == w,
            _ => false,
        };
        if ok {
            last = t;
        }
        ok
    });
    (small, last)
}

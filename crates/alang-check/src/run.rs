//! Checking properties: choosing which to run, running them (remembered counterexamples first,
//! then generated inputs, then shrinking a failure), and caching the results.

use std::collections::{BTreeSet, HashSet};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use alang_interp::Config;
use alang_store::{
    CheckRecord, Codebase, EvalContext, Hash, Implementation, Kind, LockState, MemberRef, PropInfo,
    RoundTrip,
};
use alang_syntax::Diagnostic;
use alang_types::{Ty, ints, property_params, subst_gen};

use crate::deepen::{Deepened, deepen};
use crate::enumerate::Enumerator;
use crate::evidence::Evidence;
use crate::generate::{GENERATOR_VERSION, Gen, data_names};
use crate::harness::{Extra, Harness, Trial};
use crate::order::callee_first;
use crate::precondition::preconditions;
use crate::proofcache::{self, Row};
use crate::prove::combine::{
    Attempting, PlanProof, Proving, false_failure, plan_proof, shown, with_proof,
};
use crate::prove::{Proof, ProveConfig, Prover};
use crate::rng::Rng;
use crate::shrink::shrink;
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
    /// Check every input up to a growing size (until the deadline, or `max_bound`) instead of
    /// random trials.
    /// A property without inputs still runs once. Deepening gets the first 3/4 of a property's
    /// time; if not even size 0 finishes by then, the rest goes to random trials.
    pub exhaustive: bool,
    /// Under `exhaustive`, stop deepening each property after finishing this size (`None`: until
    /// its deadline). Tests use it to be independent of the clock. A bounded pass is recorded as
    /// what it is (`exhaustive`, its bound, not complete), as if its time had run out there.
    pub max_bound: Option<u32>,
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
            max_bound: None,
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

    pub(crate) fn parse(s: &str) -> Status {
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
    /// name is listed, and of each conformance row whose handler or effect is.
    Touched(Vec<String>),
    /// Every property outside mounted libraries: known results as they are, the rest run.
    All,
    /// A spec's properties (by the definition's name), one property (`target/prop`), or a law,
    /// library ones included; reported like `All`. A handler's or an effect's name also covers
    /// its conformance rows.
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
        generator: GENERATOR_VERSION,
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
/// needs no run (written by an older version) is ignored: it may be stale. So is a sampled
/// pass by an older generator (see [`stale_sampled_pass`]).
fn cached_run(
    cb: &Codebase,
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<Option<CheckRecord>, Diagnostic> {
    Ok(cb.check_record(p.member, implementation)?.filter(|r| {
        r.status != "unimplemented"
            && r.status != "type_mismatch"
            && r.status != "effectful"
            && !stale_sampled_pass(r)
    }))
}

/// Whether `r` is a sampled pass drawn by an older generator than [`GENERATOR_VERSION`] (N5a
/// A2): its inputs may have missed what the generator draws now, so it runs again. A sampled
/// failure is kept, since its counterexample fails whatever drew it; so are example,
/// exhaustive and proved records, whose inputs don't come from the generator.
pub(crate) fn stale_sampled_pass(r: &CheckRecord) -> bool {
    r.status == "passed"
        && record_evidence(r) == Evidence::Sampled
        && r.generator < GENERATOR_VERSION
}

/// Why `p` is not checked yet, as its `Unchecked` note: [`HAS_HOLES`] when its spec's target or
/// its own member reaches a definition with holes (TH1; a law or conformance row reaches them
/// through its own dependencies, a spec's property through its target), else [`NEEDS_WORK`]
/// when its owner (a spec's target, or the law) or `p` itself has a stored todo entry, so its
/// member is stale. Holes come first: they are in todo too, and the note says what to do.
fn unready_note(cb: &Codebase, p: &PropInfo) -> Result<Option<&'static str>, Diagnostic> {
    unready(cb, p.target.as_deref(), Some(p))
}

/// [`unready_note`]'s rule over its two halves, each optional: the term `target` (a spec's
/// target, or an adequacy subject) and the property `own` (its member and its todo entry).
pub(crate) fn unready(
    cb: &Codebase,
    target: Option<&str>,
    own: Option<&PropInfo>,
) -> Result<Option<&'static str>, Diagnostic> {
    if target
        .map(|t| cb.reaches_holes(Kind::Term, t))
        .transpose()?
        == Some(true)
        || own.map(|p| cb.member_reaches_holes(p.member)).transpose()? == Some(true)
    {
        return Ok(Some(HAS_HOLES));
    }
    if target
        .map(|t| cb.in_stored_todo(Kind::Term, t))
        .transpose()?
        == Some(true)
        || own
            .map(|p| cb.in_stored_todo(p.kind, &p.name))
            .transpose()?
            == Some(true)
    {
        return Ok(Some(NEEDS_WORK));
    }
    Ok(None)
}

/// What a property is checked against, or its `Unchecked` note (see [`unready_note`]).
type Ready = Result<Implementation, &'static str>;

/// Each property with what it is checked against, or why it is not checked yet (see
/// [`unready_note`]). The view is loaded once for them all.
fn with_implementations<'a>(
    cb: &Codebase,
    props: &'a [PropInfo],
) -> Result<Vec<(&'a PropInfo, Ready)>, Diagnostic> {
    let mut ready = Vec::new();
    let mut notes = Vec::new();
    for p in props {
        let note = unready_note(cb, p)?;
        if note.is_none() {
            ready.push(p.clone());
        }
        notes.push(note);
    }
    let mut imps = cb.implementations(&ready)?.into_iter();
    Ok(props
        .iter()
        .zip(notes)
        .map(|(p, note)| {
            let imp = match note {
                Some(n) => Err(n),
                None => imps.next().ok_or(NEEDS_WORK),
            };
            (p, imp)
        })
        .collect())
}

/// Which types, by name, a selection covers.
type TypeFilter = Box<dyn Fn(&str) -> bool>;

/// The types whose round-trip law (A8) `scope` covers, by name: `T` for `T` or
/// `T/round-trip` by name, else every type outside mounted libraries.
fn round_trip_filter(cb: &Codebase, scope: &Scope) -> Result<TypeFilter, Diagnostic> {
    Ok(match scope {
        Scope::Named(n) => {
            let n = n.clone();
            Box::new(move |t: &str| n == t || n.strip_suffix("/round-trip") == Some(t))
        }
        _ => {
            let mounted = cb.mounted()?;
            Box::new(move |t: &str| !mounted(t))
        }
    })
}

/// [`select`], storing the round-trip laws it covers (A8) so they can run.
fn select_to_run(cb: &mut Codebase, scope: &Scope) -> Result<Selected, Diagnostic> {
    let keep = round_trip_filter(cb, scope)?;
    let laws = cb.via_laws_of(&*keep)?;
    select(cb, scope, laws)
}

/// [`select`] for reading cached results: the round-trip laws are hashed, not stored.
fn select_known(cb: &Codebase, scope: &Scope) -> Result<Selected, Diagnostic> {
    let keep = round_trip_filter(cb, scope)?;
    let laws = cb.known_via_laws(&*keep)?;
    select(cb, scope, laws)
}

/// The properties a scope covers, and the results of its round-trip laws that do not check.
type Selected = (Vec<PropInfo>, Vec<CheckResult>);

/// A round-trip law that does not check (`RoundTrip::Broken`): failed, with why as its fault.
fn broken_law(name: String, why: &Diagnostic) -> CheckResult {
    let mut fault = format!("{}: {}", why.code, why.message);
    if let Some(h) = &why.hint {
        fault.push_str(&format!("; {h}"));
    }
    CheckResult {
        property: name,
        status: Status::Failed,
        counterexample: None,
        fault: Some(fault),
        seed: 0,
        trials: 0,
        discarded: None,
        warnings: Vec::new(),
        drifted: false,
        evidence: None,
        proof: None,
    }
}

/// The properties `scope` covers: the named ones and the round-trip laws `laws` it covers
/// (`round_trip_filter`), after the rest; and the results of those laws that do not check,
/// reported where `scope` reports known results.
fn select(cb: &Codebase, scope: &Scope, laws: Vec<RoundTrip>) -> Result<Selected, Diagnostic> {
    let mut ok = Vec::new();
    let mut broken = Vec::new();
    for l in laws {
        match l {
            RoundTrip::Law(p) => ok.push(p),
            RoundTrip::Broken { name, why } => {
                let reported = match scope {
                    Scope::Stale => false,
                    Scope::Touched(names) => names
                        .iter()
                        .any(|n| *n == name || name.strip_suffix("/round-trip") == Some(n)),
                    Scope::All | Scope::Named(_) => true,
                };
                if reported {
                    broken.push(broken_law(name, &why));
                }
            }
        }
    }
    let props = cb.props()?;
    let Scope::Named(n) = scope else {
        let mounted = cb.mounted()?;
        let chosen = props
            .into_iter()
            .filter(|p| !mounted(p.target.as_deref().unwrap_or(&p.name)))
            .chain(ok)
            .collect();
        return Ok((chosen, broken));
    };
    // A handler's or an effect's name also selects its conformance rows (V8 §3).
    let rows = conformances_of(cb, std::slice::from_ref(n))?;
    let chosen: Vec<PropInfo> = props
        .into_iter()
        .filter(|p| &p.name == n || p.target.as_deref() == Some(n) || rows.contains(&p.name))
        .chain(ok)
        .collect();
    if chosen.is_empty() && broken.is_empty() {
        if let Some(d) = not_a_property(cb, n)? {
            return Err(d);
        }
        let hint = match n.strip_suffix("/round-trip") {
            Some(t) => format!(
                "only a type with both generate-via and canonical-via has a round-trip law; `view {t}` shows its options"
            ),
            // An effect's laws never run on their own (V8 §3): a conformance runs them.
            None if !cb.effect_laws(n)?.is_empty() => format!(
                "`{n}`'s laws never run on their own: (conforms HANDLER {n}) adds rows that check {n}'s laws"
            ),
            None => "`ls` lists properties (`name/prop`) and laws; `check T` checks the round-trip law of a type T with generate-via and canonical-via".to_string(),
        };
        return Err(Diagnostic::new(
            "store.not_found",
            format!("`{n}` has no spec and is not a law or a property"),
        )
        .hint(hint));
    }
    Ok((chosen, broken))
}

/// The conformance rows (`H/L`, V8 §3) whose handler or effect is one of `names`.
fn conformances_of(cb: &Codebase, names: &[String]) -> Result<HashSet<String>, Diagnostic> {
    Ok(cb
        .conformances()?
        .into_iter()
        .filter(|(_, c)| names.iter().any(|n| *n == c.handler || *n == c.effect))
        .map(|(row, _)| row)
        .collect())
}

/// `scope`, with a `Touched` scope also listing the conformance rows of the handlers and
/// effects it lists: a conformance row is a law with no target, so its owners are not
/// otherwise known from its name.
fn with_conformances(cb: &Codebase, scope: &Scope) -> Result<Scope, Diagnostic> {
    let Scope::Touched(names) = scope else {
        return Ok(scope.clone());
    };
    let mut out = names.clone();
    out.extend(conformances_of(cb, names)?);
    out.sort();
    out.dedup();
    Ok(Scope::Touched(out))
}

/// The hint for a spec's requires rows: check its props, or, when it has none, add one.
fn props_hint(cb: &Codebase, target: &str) -> Result<String, Diagnostic> {
    Ok(if cb.spec_props(target)?.is_empty() {
        format!(
            "`{target}`'s spec has no props yet: add a (prop NAME (fn (args) BOOL)) row with `update`"
        )
    } else {
        format!("check the spec's props, e.g. `check {target}`")
    })
}

/// `check.not_a_property` when `name` is a requires row (`target/RNAME`, V6 A16): a
/// precondition, not a property. Shared by `check`, adequacy and replay.
pub(crate) fn requires_row(cb: &Codebase, name: &str) -> Result<Option<Diagnostic>, Diagnostic> {
    let Some((target, _)) = name.rsplit_once('/') else {
        return Ok(None);
    };
    if !cb.requires_names()?.contains(name) {
        return Ok(None);
    }
    Ok(Some(
        Diagnostic::new(
            "check.not_a_property",
            format!(
                "`{name}` is a requires row of `{target}`'s spec, a precondition, not a property: it filters the inputs of the props that call `{target}` on their own inputs, and calls to `{target}` are checked against it at their call sites with prove (MCP `prove: true`, CLI `--prove`)"
            ),
        )
        .hint(props_hint(cb, target)?),
    ))
}

/// `store.not_found`, saying so, when `name` is a target whose spec has only requires rows,
/// so it has no props to check. Called only once `name` selected no property.
pub(crate) fn requires_only_spec(
    cb: &Codebase,
    name: &str,
) -> Result<Option<Diagnostic>, Diagnostic> {
    let has_requires = cb
        .requires_names()?
        .iter()
        .any(|r| r.rsplit_once('/').is_some_and(|(t, _)| t == name));
    if !has_requires {
        return Ok(None);
    }
    Ok(Some(
        Diagnostic::new(
            "store.not_found",
            format!("`{name}`'s spec has only requires rows (preconditions), no props to check"),
        )
        .hint(props_hint(cb, name)?),
    ))
}

/// Why `name`, which selects no property, cannot be checked: it is a requires row, or a spec
/// with only requires rows; `None` otherwise.
pub(crate) fn not_a_property(cb: &Codebase, name: &str) -> Result<Option<Diagnostic>, Diagnostic> {
    match requires_row(cb, name)? {
        Some(d) => Ok(Some(d)),
        None => requires_only_spec(cb, name),
    }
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

/// The type whose round-trip law (A8) `p` is: no other property's name holds a `/` (a spec
/// row has a target).
fn round_trip_of(p: &PropInfo) -> Option<&str> {
    match p.target {
        None => p.name.strip_suffix("/round-trip"),
        Some(_) => None,
    }
}

/// Whether `scope` reports a result of `p` known without running it (a cached result, or
/// `Unimplemented`/`TypeMismatch`/`Effectful`), rather than omitting it.
fn reports_known(scope: &Scope, p: &PropInfo) -> bool {
    match scope {
        Scope::Stale => false,
        Scope::Touched(names) => names.iter().any(|n| {
            *n == p.name
                || p.target.as_deref() == Some(n.as_str())
                || round_trip_of(p) == Some(n.as_str())
        }),
        Scope::All | Scope::Named(_) => true,
    }
}

const NEEDS_WORK: &str = "it needs work first; see todo";

/// The note on a property over code with holes (TH1): never run, proved or recorded.
pub(crate) const HAS_HOLES: &str = "has holes";

/// Whether the trial `t` reached a typed hole (`eval.hole`, TH1): a via function the hole rows
/// don't follow (a data type has no deps edge to it). It says nothing about the property.
fn holed(t: &Trial) -> bool {
    matches!(t, Trial::Fail(Some(f)) if code(f) == "eval.hole")
}

/// `p`'s result when its code has holes.
fn has_holes(p: &PropInfo) -> CheckResult {
    result(p, Status::Unchecked, Some(HAS_HOLES.into()), 0, 0)
}

/// Whether `r` is [`has_holes`]'s result.
fn is_has_holes(r: &CheckResult) -> bool {
    r.status == Status::Unchecked && r.fault.as_deref() == Some(HAS_HOLES)
}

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
/// enumeration, or a sampled pass by an older generator (see `cached_run`), or when a seed is
/// given; and records what ran. A pass weaker than the cached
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
/// [`alang_smt::STACK`]-sized thread with one solver, started by the first attempt or, before
/// any, while planning, by the first valid cached proof whose solver must be compared (A15).
/// Without `cfg.prove`, the call runs on such a thread too when the image has modular proofs
/// (V6 A9): deciding their validity runs mono and the encoder.
pub fn check(
    cb: &mut Codebase,
    scope: &Scope,
    cfg: &CheckConfig,
) -> Result<Vec<CheckResult>, Diagnostic> {
    check_report(cb, scope, cfg).map(|r| r.results)
}

/// A caller whose call-site precondition checks (spec §5, V6 A20) could not run or were
/// undecided, under `prove`: its calls are not checked against their callees' requires.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UncheckedCaller {
    /// The spec's target (the implementation's name).
    pub caller: String,
    /// Why: `uses String in shout`, `possible division by zero at PATH`, an undecided query.
    pub reason: String,
}

/// What [`check_report`] gives: [`check`]'s results, and what the call could not say about
/// them.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckReport {
    pub results: Vec<CheckResult>,
    /// V6 A20: with `prove` and a solver, the callers with direct calls to callees with
    /// requires rows whose checks could not run or were undecided, in order. Never a cached or
    /// site-less caller; empty without `prove` or without a solver.
    pub unchecked_callers: Vec<UncheckedCaller>,
}

/// [`check`], with the call-level findings a reply shows beside the results: the callers
/// whose precondition checks could not run (V6 A20, `check.preconditions_unchecked`).
pub fn check_report(
    cb: &mut Codebase,
    scope: &Scope,
    cfg: &CheckConfig,
) -> Result<CheckReport, Diagnostic> {
    match &cfg.prove {
        None if cb.has_modular_proofs()? => {
            alang_smt::on_stack(move || check_with(cb, scope, cfg, None))
        }
        None => check_with(cb, scope, cfg, None),
        Some(pc) => {
            let pc = pc.clone();
            let prover = Prover::new(pc).with_halt(cfg.trial.halt.clone());
            alang_smt::on_stack(move || check_with(cb, scope, cfg, Some(prover)))
        }
    }
}

fn check_with(
    cb: &mut Codebase,
    scope: &Scope,
    cfg: &CheckConfig,
    prover: Option<Prover>,
) -> Result<CheckReport, Diagnostic> {
    let deadline = Instant::now() + cfg.time;
    let scope = &with_conformances(cb, scope)?;
    let (selected, broken) = select_to_run(cb, scope)?;
    // Under `prove`, callees first (see `order.rs`), so a caller's modular proof sees its
    // callees' final props; results are still reported in the scope's order (`ranks`).
    let (selected, ranks): (Vec<PropInfo>, Vec<usize>) = if prover.is_some() {
        let order = callee_first(cb, &selected)?;
        (order.iter().map(|&i| selected[i].clone()).collect(), order)
    } else {
        let n = selected.len();
        (selected, (0..n).collect())
    };
    let cx = cb.eval_context()?;
    // One validity memo for the whole call (A9), dropped by every proof stored or forgotten.
    let mut cache = proofcache::Cache::load(cb)?;
    let mut proving = prover.map(|prover| Proving::new(prover, &cx));
    /// What is done with one property: a result known without a run, nothing, or a run (a
    /// sampling run when `sample`, else the cached record; then an attempt when `eligible`
    /// and it has no valid proof by then).
    enum Plan<'a> {
        /// With its property and, for a spec property, its implementation (a caller, A11).
        Known(CheckResult, &'a PropInfo, Option<MemberRef>),
        Skip,
        Run {
            p: &'a PropInfo,
            implementation: Option<MemberRef>,
            cached: Option<CheckRecord>,
            sample: bool,
            /// With `prove`: attempted unless a valid proof is found when it is reached.
            eligible: bool,
            proof: PlanProof,
        },
    }
    let mut plan = Vec::new();
    for (p, imp) in with_implementations(cb, &selected)? {
        let imp = match imp {
            Ok(imp) => imp,
            Err(note) => {
                let r = result(p, Status::Unchecked, Some(note.into()), 0, 0);
                plan.push(Plan::Known(annotate(cb, p, r), p, None));
                continue;
            }
        };
        let implementation = match runnable(p, &imp) {
            Ok(m) => m,
            Err(r) => {
                plan.push(if reports_known(scope, p) {
                    Plan::Known(annotate(cb, p, r), p, None)
                } else {
                    Plan::Skip
                });
                continue;
            }
        };
        let cached = cached_run(cb, p, implementation)?;
        let proof = plan_proof(cb, &mut cache, p, implementation, proving.as_mut())?;
        let sample = needs_run(cb, &cx, p, cfg, &cached, proof.proved())?;
        // With `prove`, a property without a valid proof is attempted, even when its cached
        // record needs no run: one the scope reports, or one an attempt could change.
        let eligible = proving.is_some()
            && (sample
                || reports_known(scope, p)
                || cached.as_ref().is_some_and(|c| {
                    let status = Status::parse(&c.status);
                    status == Status::Passed || false_failure(status, c.fault.as_deref())
                }));
        // A valid modular proof rests on other proofs, which a store or forget earlier in this
        // call may change (V6 A9): under `prove` it is decided again when it is reached, and
        // attempted if it no longer holds.
        let modular = matches!(proof.valid.as_ref().map(|v| v.row), Some(Row::Modular(_)));
        plan.push(if sample || (eligible && (!proof.proved() || modular)) {
            Plan::Run {
                p,
                implementation,
                cached,
                sample,
                eligible,
                proof,
            }
        } else {
            match &cached {
                Some(r) if reports_known(scope, p) => {
                    let r = shown(
                        cb,
                        &mut cache,
                        p,
                        implementation,
                        from_record(p, r),
                        proof.valid,
                    )?;
                    Plan::Known(annotate(cb, p, r), p, implementation)
                }
                _ => Plan::Skip,
            }
        });
    }
    // Under `exhaustive`, deepening runs until its deadline (or stops at `max_bound`, and the
    // properties after it share what it left), so the time is shared among the properties that
    // are sampled.
    let mut left = plan
        .iter()
        .filter(|w| matches!(w, Plan::Run { sample: true, .. }))
        .count();
    let mut out = Vec::new();
    // Each result's spec target, and the callers (A11): the distinct implementations of the
    // spec properties reported, in order.
    let mut owners: Vec<Option<String>> = Vec::new();
    let mut callers: Vec<(String, MemberRef)> = Vec::new();
    let mut reported: Vec<usize> = Vec::new();
    let mut report = |out: &mut Vec<CheckResult>, r, p: &PropInfo, imp: Option<MemberRef>, rank| {
        reported.push(rank);
        if let (Some(t), Some(m)) = (&p.target, imp)
            // By target, not member: equal definitions under two names are one member, and
            // each target's results get the warnings under its own name (computed once).
            && !callers.iter().any(|(n, c)| *c == m && n == t)
        {
            callers.push((t.clone(), m));
        }
        owners.push(p.target.clone());
        out.push(r);
    };
    // Each plan entry is one property of `selected`, in order.
    for (work, &rank) in plan.into_iter().zip(&ranks) {
        let (p, implementation, cached, sample, eligible, proof) = match work {
            Plan::Known(r, p, imp) => {
                report(&mut out, r, p, imp, rank);
                continue;
            }
            Plan::Skip => continue,
            Plan::Run {
                p,
                implementation,
                cached,
                sample,
                eligible,
                proof,
            } => (p, implementation, cached, sample, eligible, proof),
        };
        // A proof stored or forgotten since planning (an earlier property's) may change this
        // one's validity (V6 A9): decide it again. One now valid needs no attempt.
        let proof = if proof.epoch == cache.epoch() {
            proof
        } else {
            plan_proof(cb, &mut cache, p, implementation, proving.as_mut())?
        };
        let attempt = eligible && !proof.proved();
        // Kept for its modular proof's sake, still valid, and not one the scope reports.
        if !sample && !attempt && !reports_known(scope, p) {
            continue;
        }
        let (r, lowered) = if sample {
            let until = if cfg.exhaustive {
                share(deadline, left)
            } else {
                deadline
            };
            left -= 1;
            let (r, lowered) = if stopped(deadline, &cfg.trial) {
                (result(p, Status::Unchecked, None, 0, 0), None)
            } else {
                run_prop(cb, &cx, p, implementation, cfg, until)?
            };
            // The strongest evidence is what is kept and shown.
            let r = match cached.as_ref().filter(|c| weaker(&r, c)) {
                Some(c) => from_record(p, c),
                None => {
                    if recordable(&r) {
                        cb.record_check(&to_record(p, implementation, &r))?;
                        cache.checked(false_failure(r.status, r.fault.as_deref()));
                    }
                    r
                }
            };
            (r, lowered)
        } else {
            let r = match &cached {
                Some(c) => from_record(p, c),
                None => result(p, Status::Unchecked, None, 0, 0),
            };
            (r, None)
        };
        let r = match &mut proving {
            // A run that reached a hole (a via function's) has nothing to prove yet.
            Some(pv) if attempt && !is_has_holes(&r) => {
                let job = Attempting {
                    cx: &cx,
                    p,
                    implementation,
                    cfg,
                    deadline,
                    relabel: proof
                        .valid
                        .as_ref()
                        .map(|v| v.row)
                        .filter(|_| proof.relabel),
                };
                // The attempt's own outcome stands: a fresh proof is shown by it.
                job.prove(cb, pv, &mut cache, r, lowered)?
            }
            _ => shown(cb, &mut cache, p, implementation, r, proof.valid)?,
        };
        let r = annotate(cb, p, r);
        report(&mut out, r, p, implementation, rank);
    }
    // Back to the scope's order.
    let mut back: Vec<usize> = (0..out.len()).collect();
    back.sort_by_key(|&i| reported[i]);
    let mut slots: Vec<Option<(CheckResult, Option<String>)>> =
        out.into_iter().zip(owners).map(Some).collect();
    let (mut out, owners): (Vec<CheckResult>, Vec<Option<String>>) = back
        .iter()
        .map(|&i| slots[i].take().expect("each once"))
        .unzip();
    // Spec §5 (A11): with `prove`, the callers' call sites, each caller's warnings on its
    // first result.
    let mut unchecked_callers = Vec::new();
    if let Some(pv) = &mut proving
        && !callers.is_empty()
    {
        let found = preconditions(cb, &cx, pv, &callers, cfg, deadline);
        for (target, ws) in found.warnings {
            if let Some(i) = owners.iter().position(|o| o.as_deref() == Some(&target)) {
                out[i].warnings.extend(ws);
            }
        }
        unchecked_callers = found.unchecked;
    }
    out.extend(broken);
    Ok(CheckReport {
        results: out,
        unchecked_callers,
    })
}

/// The cached results for `name` (a spec's definition, a property or a law), without running
/// anything: `Unchecked` where there is none, or where its owner needs work first. A pass with
/// a valid cached proof is `proved`.
///
/// Runs on the caller's thread, which must have an [`alang_smt::STACK`]-sized stack when the
/// image may have modular proofs (V6 A9): their validity runs mono and the encoder, which
/// recurse. The MCP worker, its only caller, runs on such a thread (`RUN_STACK`).
pub fn cached(cb: &Codebase, name: &str) -> Result<Vec<CheckResult>, Diagnostic> {
    let (selected, broken) = select_known(cb, &Scope::Named(name.to_string()))?;
    let mut out = known(cb, &selected)?;
    out.extend(broken);
    Ok(out)
}

/// The cached results of every named property, without running anything (see [`cached`]).
/// Round-trip laws (A8) are left out: `ls`, its caller, lists names, and reading them costs a
/// view; [`cached`] reads one by its type's name. Like
/// [`cached`], it needs an [`alang_smt::STACK`]-sized stack when the image may have modular
/// proofs.
pub fn cached_all(cb: &Codebase) -> Result<Vec<CheckResult>, Diagnostic> {
    known(cb, &cb.props()?)
}

fn known(cb: &Codebase, selected: &[PropInfo]) -> Result<Vec<CheckResult>, Diagnostic> {
    // One validity memo for the whole call (A9); nothing is stored or forgotten here.
    let mut cache = proofcache::Cache::load(cb)?;
    let mut out = Vec::new();
    for (p, imp) in with_implementations(cb, selected)? {
        let imp = match imp {
            Ok(imp) => imp,
            Err(note) => {
                let r = result(p, Status::Unchecked, Some(note.into()), 0, 0);
                out.push(annotate(cb, p, r));
                continue;
            }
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
        let proof = cache.valid(cb, p, implementation)?.map(|v| v.proof);
        let (r, _) = with_proof(cb, p, r, proof);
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

/// What a harness for inputs of types `tys` is lowered with: the data groups, so that every
/// constructor an input can hold is in the program, and the generate-via types an input is
/// built through, with their functions (A2).
pub(crate) fn extra_data(cx: &EvalContext, tys: &[Ty]) -> Extra {
    let mut names = BTreeSet::new();
    for t in tys {
        data_names(cx.env(), t, &mut names);
    }
    let data = names
        .iter()
        .filter_map(|n| cx.resolver().data(n).map(|(h, _)| h))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    // A twin's generate-via is the canonical twin's (A1.5), so these names cover every twin.
    let vias = names
        .iter()
        .filter_map(|n| {
            let c = cx.env().data(n)?.via_ctor.as_deref()?;
            Some((n.clone(), c.name.clone()))
        })
        .collect();
    Extra { data, vias }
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

/// A property lowered to run: its input types (type variables at `Int`), the data groups its
/// inputs need, the interpreter limits it was lowered with, and its harness.
pub(crate) struct Lowered {
    pub(crate) tys: Vec<Ty>,
    pub(crate) extra: Extra,
    pub(crate) config: Config,
    pub(crate) harness: Harness,
}

/// Why a property could not be lowered.
pub(crate) enum Unlowered {
    /// Its types are out of date (see `todo`).
    OutOfDate,
    /// Lowering failed (or ran out of time), with these diagnostics.
    Failed(Vec<Diagnostic>),
}

/// Lowers `p` against `implementation`, with `trial`'s limits. Lowering may evaluate
/// (expansions), so its timeout is also capped by what is left before `deadline`; the harness
/// keeps those limits for its trials.
pub(crate) fn harness_for(
    cb: &Codebase,
    cx: &EvalContext,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    trial: &Config,
    deadline: Instant,
) -> Result<Result<Lowered, Unlowered>, Diagnostic> {
    let Some(tys) = param_types(cb, cx, p)? else {
        return Ok(Err(Unlowered::OutOfDate));
    };
    let extra = extra_data(cx, &tys);
    let config = Config {
        timeout: trial
            .timeout
            .min(deadline.saturating_duration_since(Instant::now())),
        ..trial.clone()
    };
    Ok(
        match Harness::new(cb, cx, p.member, implementation, &extra, &config) {
            Ok(harness) => Ok(Lowered {
                tys,
                extra,
                config,
                harness,
            }),
            Err(ds) => Err(Unlowered::Failed(ds)),
        },
    )
}

/// Samples `p` before `deadline`: its result, and, when it lowered, what it was lowered to
/// (so that an attempt can replay models with the same harness).
fn run_prop(
    cb: &mut Codebase,
    cx: &EvalContext,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    cfg: &CheckConfig,
    deadline: Instant,
) -> Result<(CheckResult, Option<Lowered>), Diagnostic> {
    let seed = match cfg.seed {
        Seed::Derived => derived_seed(p.member, implementation),
        Seed::Fixed(s) => s,
        Seed::Random => random_seed(),
    };
    let low = match harness_for(cb, cx, p, implementation, &cfg.trial, deadline)? {
        Ok(low) => low,
        Err(Unlowered::OutOfDate) => {
            let why = "its types are out of date; see `todo`";
            return Ok((result(p, Status::Unchecked, Some(why.into()), 0, 0), None));
        }
        Err(Unlowered::Failed(ds)) => {
            let fault = ds.first().map(|d| format!("{}: {}", d.code, d.message));
            // Cut short by the deadline or a halt: it says nothing about the property.
            if fault.as_deref().is_some_and(|f| cut_short(f, deadline)) {
                return Ok((result(p, Status::Unchecked, None, seed, 0), None));
            }
            return Ok((result(p, Status::Failed, fault, seed, 0), None));
        }
    };
    let r = sample(cb, cx, p, implementation, cfg, deadline, seed, &low)?;
    Ok((r, Some(low)))
}

/// Samples the lowered property `low` (remembered counterexamples, then enumeration or random
/// trials, then shrinking a failure).
#[allow(clippy::too_many_arguments)]
fn sample(
    cb: &mut Codebase,
    cx: &EvalContext,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    cfg: &CheckConfig,
    deadline: Instant,
    seed: u64,
    low: &Lowered,
) -> Result<CheckResult, Diagnostic> {
    let Lowered {
        tys,
        extra,
        config: lower_cfg,
        harness,
    } = low;
    let g = Gen::new(cx.env(), cx.resolver(), tys);
    // For a conditional property, a second harness computing only its precondition, to count
    // the passing trials that held only because the precondition was false.
    let pre = cb
        .term_group(&p.member.hash)?
        .get(p.member.idx as usize)
        // A failed lookup only loses the guard merge: V1's precondition, still a sound one.
        .and_then(|d| precondition(d, &|h: &Hash| cb.is_requires_group(h).unwrap_or(false)))
        .and_then(|d| Harness::from_body(cb, cx, d.body, implementation, extra, lower_cfg).ok());
    let mut discarded = 0u32;
    let unchecked = || result(p, Status::Unchecked, None, seed, 0);
    // A trial cut short by a deadline (`at`) or a halt says nothing about the property.
    let cut = |t: &Trial, at: Instant| matches!(t, Trial::Budget(f) if cut_short(f, at));
    let out_of_time = |t: &Trial| cut(t, deadline);
    let trials = trials_for(tys, cfg);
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
        // An input built through a generate-via that is no longer the type's (a twin now
        // ranks first, A1.5) is stale: the type is generated another way now.
        .filter(|a| a.len() == tys.len() && harness.builds(a))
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
        let outcome = deepen(&en, tys, deepen_until, cfg.max_bound, &mut |args| {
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
                too_big,
            } => {
                let mut r = result(p, Status::Passed, None, 0, trials);
                r.discarded = pre.as_ref().map(|_| discarded);
                r.evidence = Some(Evidence::Exhaustive { bound, complete });
                // Not recorded with the result: shown only by the run that stopped.
                if let Some(n) = too_big {
                    r.warnings.push(Warning {
                        code: "check.exhaustive_stopped".into(),
                        message: format!(
                            "stopped after size {bound}: enumerating size {n} would pass the limit of {} value nodes in all, so the rest of the time was not used",
                            crate::enumerate::MAX_NODES
                        ),
                    });
                }
                return Ok(r);
            }
            // Already one of the smallest failing inputs, so it is not shrunk.
            Deepened::Failed {
                args,
                trial,
                bound,
                trials,
            } => {
                if holed(&trial) {
                    return Ok(has_holes(p));
                }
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
    // A hole is not a failure: nothing to shrink or remember.
    if holed(&first) {
        return Ok(has_holes(p));
    }
    let (small, last) = shrink_failure(&g, tys, harness, args, first, cfg, deadline);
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

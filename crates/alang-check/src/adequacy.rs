//! Mutation adequacy: how much a spec (or a law, for a chosen definition) constrains its
//! subject. Each mutant of the subject is tried inside its own rolled-back scratch update; a
//! mutant every property still passes "survives" and points at a gap in the spec.

use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use alang_store::{Codebase, Hash, Implementation, Kind, MemberRef, PropInfo};
use alang_syntax::{Diagnostic, TopLevel, parse_program};
use serde::{Deserialize, Serialize};

use crate::generate::GENERATOR_VERSION;
use crate::mutate::{OPERATORS_VERSION, mutants};
use crate::run::{CheckConfig, Scope, Seed, Status, check, halted, stopped};

#[derive(Debug, Clone)]
pub struct AdequacyConfig {
    /// The checks each mutant runs (trials, sizes, per-trial limits, seed). Its `time` is
    /// ignored: each mutant gets what is left of `time` below. Its `prove` is ignored
    /// too: a proof says nothing about a mutant (spec §6), so adequacy never starts a solver.
    /// A requested `check.trial.halt` ends the call early, as if its time ran out.
    pub check: CheckConfig,
    /// The most mutants to try. When there are more, that many are picked at an even stride
    /// over the whole ordered list, and the rest are counted in `Adequacy::capped`.
    pub max_mutants: usize,
    /// The wall-clock budget for the whole call.
    pub time: Duration,
}

impl Default for AdequacyConfig {
    fn default() -> Self {
        AdequacyConfig {
            check: CheckConfig::default(),
            max_mutants: 200,
            time: Duration::from_secs(10),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Survivor {
    pub operator: String,
    pub path: String,
    /// The whole mutated definition.
    pub mutant_source: String,
    /// `- before\n+ after` of the changed subexpression.
    pub diff: String,
}

/// Which mutant: where it changed the subject and how. Two runs over the same subject (a spec's
/// and a law's) generate the same mutants, so this matches them up across runs.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct MutantId {
    pub path: String,
    /// `- before\n+ after`, as in `Survivor::diff`.
    pub diff: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Adequacy {
    /// The spec's definition or the law.
    pub name: String,
    /// The definition that was mutated.
    pub subject: String,
    pub killed: u32,
    /// The `killed` mutants, in the order they ran. A mutant in neither this nor `survived` was
    /// dropped, unrun or capped: this run says nothing about it.
    #[serde(default)]
    pub killed_mutants: Vec<MutantId>,
    pub run: u32,
    pub survived: Vec<Survivor>,
    /// Mutants not tried because time ran out.
    pub unrun: u32,
    /// Mutants not tried because of `max_mutants`.
    pub capped: u32,
    /// Mutants tried but dropped: they did not fit (the update failed, or left the subject or
    /// a property being checked needing work, or the spec no longer conforms), or they were
    /// equivalent to the subject or to an earlier mutant. `run + dropped + unrun + capped` is
    /// the number of mutants generated.
    pub dropped: u32,
    /// Of the `dropped` mutants, those that did not apply (did not type-check, or the re-affirm
    /// of a claim they made stale was refused), which is normal.
    #[serde(default)]
    pub unapplied: u32,
    /// Of the `dropped` mutants, those that applied but left a definition the properties reach
    /// in todo, so the properties never ran them. See [`STUCK_IN_TODO_HINT`].
    #[serde(default)]
    pub stuck_in_todo: u32,
    /// Set when no mutant ran, so the score says nothing about the spec.
    pub warning: Option<String>,
}

/// What to do about [`Adequacy::stuck_in_todo`] mutants.
pub const STUCK_IN_TODO_HINT: &str = "a definition between the subject and the properties went to todo with each of these mutants, so they were never checked; apply one with update and read todo for the reason";

/// The code of the note on [`Adequacy::stuck_in_todo`] mutants.
pub const STUCK_IN_TODO: &str = "adequacy.stuck_in_todo";

/// The code of the warning for a run in which no mutant ran ([`no_mutants_ran`]).
pub const NO_MUTANTS_RAN: &str = "adequacy.no_mutants_ran";

/// The message of the `adequacy.no_mutants_ran` warning, when no mutant ran: why
/// ([`Adequacy::warning`]), then where the generated mutants went.
pub fn no_mutants_ran(a: &Adequacy) -> Option<String> {
    let w = a.warning.as_ref()?;
    let generated = a.run + a.dropped + a.unrun + a.capped;
    if generated == 0 {
        return Some(w.clone());
    }
    Some(format!(
        "{w} ({generated} generated: {} dropped, of which {} did not apply and {} stayed in todo; {} not run; {} capped)",
        a.dropped, a.unapplied, a.stuck_in_todo, a.unrun, a.capped
    ))
}

fn no_target(msg: String, hint: &str) -> Diagnostic {
    Diagnostic::new("check.no_target", msg).hint(hint)
}

/// Fails when the subject or one of the properties reaches holes (TH1) or has a stored todo
/// entry: every check of a mutant would then be `Unchecked`, and the result would be empty
/// rather than a score.
fn healthy(cb: &Codebase, props: &[PropInfo], subject: &str) -> Result<(), Diagnostic> {
    let mut holed = Vec::new();
    if cb.reaches_holes(Kind::Term, subject)? {
        holed.push(subject.to_string());
    }
    for p in props {
        if cb.member_reaches_holes(p.member)? {
            holed.push(p.name.clone());
        }
    }
    if !holed.is_empty() {
        return Err(Diagnostic::new(
            "check.needs_work",
            format!(
                "{} has holes, so no mutant can be checked",
                holed.join(", ")
            ),
        )
        .hint("fill them first (`todo` lists each hole with its type and candidates)"));
    }
    let mut stale = Vec::new();
    if cb.in_stored_todo(Kind::Term, subject)? {
        stale.push(subject.to_string());
    }
    for p in props {
        if cb.in_stored_todo(p.kind, &p.name)? {
            stale.push(p.name.clone());
        }
    }
    if stale.is_empty() {
        return Ok(());
    }
    Err(Diagnostic::new(
        "check.needs_work",
        format!(
            "{} needs work, so no mutant can be checked",
            stale.join(", ")
        ),
    )
    .hint("fix the entries in `todo` first"))
}

/// The properties `name` selects (a spec's definition, or a law) and the subject to mutate.
fn subject(
    cb: &Codebase,
    name: &str,
    target: Option<&str>,
) -> Result<(Vec<PropInfo>, String), Diagnostic> {
    let props: Vec<PropInfo> = cb
        .props()?
        .into_iter()
        .filter(|p| p.name == name || p.target.as_deref() == Some(name))
        .collect();
    let Some(first) = props.first() else {
        if let Some(d) = crate::run::not_a_property(cb, name)? {
            return Err(d);
        }
        return Err(Diagnostic::new(
            "store.not_found",
            format!("`{name}` has no spec and is not a law"),
        )
        .hint("adequacy takes a definition with a spec, or a law with a target"));
    };
    if first.kind == Kind::Law {
        let Some(t) = target else {
            return Err(no_target(
                format!("`{name}` is a law, so it has no single subject"),
                "name the definition to mutate with `target`",
            ));
        };
        // The law was just found, so `not_found` here means the target is not a current
        // definition (absent, a data type, a law...).
        let depends = match cb.depends_on(Kind::Law, name, t) {
            Err(d) if d.code == "store.not_found" => {
                return Err(no_target(
                    format!("`{t}` is not a current definition, so it cannot be mutated"),
                    "name a definition (a `def`) the law uses as `target`",
                ));
            }
            r => r?,
        };
        if !depends {
            return Err(no_target(
                format!(
                    "`{name}` does not depend on `{t}`, so every mutant of `{t}` would survive"
                ),
                "choose a definition the law uses, directly or indirectly",
            ));
        }
        healthy(cb, &props, t)?;
        return Ok((props, t.to_string()));
    }
    let t = first.target.clone().unwrap_or_default();
    if target.is_some_and(|x| x != t) {
        return Err(no_target(
            format!("a spec's subject is its own definition, `{t}`"),
            "omit `target` for specs",
        ));
    }
    healthy(cb, &props, &t)?;
    match cb.implementation(first)? {
        Implementation::Term(_) => Ok((props, t)),
        _ => Err(no_target(
            format!("`{t}` has no implementation that conforms to its spec"),
            "define it (or fix its type) first; `check` shows why",
        )),
    }
}

/// Fails unless every property passes on the unmutated subject. A property that already fails
/// would "kill" every mutant, scoring a broken spec 100%. Usually a cache hit. Results are
/// checked one property at a time, as for each mutant.
fn baseline(
    cb: &mut Codebase,
    props: &[PropInfo],
    subject: &str,
    cfg: &AdequacyConfig,
    deadline: Instant,
) -> Result<(), Diagnostic> {
    let mut bad = Vec::new();
    let mut out_of_time = true;
    for p in props {
        let ccfg = CheckConfig {
            time: deadline.saturating_duration_since(Instant::now()),
            prove: None,
            ..cfg.check.clone()
        };
        for r in check(cb, &Scope::Named(p.name.clone()), &ccfg)? {
            if r.status != Status::Passed {
                out_of_time &= r.status == Status::Unchecked && r.fault.is_none();
                bad.push(format!("{} ({})", r.property, r.status.as_str()));
            }
        }
    }
    if bad.is_empty() {
        return Ok(());
    }
    // A property the halt left unchecked says nothing about the spec.
    if out_of_time && halted(&cfg.check.trial) {
        return Err(Diagnostic::new(
            "check.cancelled",
            "the check was cancelled before its mutants ran",
        ));
    }
    let hint = if out_of_time {
        "time ran out checking the spec on the current implementation; raise the time budget"
    } else {
        "the spec doesn't pass on the current implementation; fix it before measuring adequacy"
    };
    Err(Diagnostic::new(
        "check.needs_work",
        format!(
            "{} did not pass on the current `{subject}`, so no mutant can be scored",
            bad.join(", ")
        ),
    )
    .hint(hint))
}

/// How mutants are scored (which run, which are dropped). Part of the cache key, so bump it
/// when that changes. 2: mutants of an assumed-total subject carry the assumption. 3: a
/// survivor whose properties reach a definition it broke is dropped. 4: results list the killed
/// mutants (`killed_mutants`); a law's mutant that no longer conforms to its target's own spec is
/// dropped. 5: results count the `unapplied` and `stuck_in_todo` mutants. 6: every assumption
/// in force that a mutant makes stale is re-affirmed, not only the subject's. 7: the
/// Float generator samples edge magnitudes (N5a S5-5).
const SCORING_VERSION: u32 = 7;

fn spec_key(props: &[PropInfo]) -> Hash {
    let ms: Vec<MemberRef> = props.iter().map(|p| p.member).collect();
    alang_store::spec_key(&ms)
}

/// What a cached result depends on besides the properties, the subject and the trials: the
/// mutant cap, the operator set, the sampler ([`GENERATOR_VERSION`]), the seed, and whether
/// the subject is assumed total (its mutants then carry the claim). `None` for a random seed,
/// which is never cached.
/// Like P0's check cache, it deliberately leaves out the per-trial interpreter limits
/// (`cfg.check.trial`), and also `max_size`, `shrink_limit` and the time budget.
///
/// It also covers every assumption in force (`claims`: each name and the member it is about):
/// a mutant's scratch re-affirms those it makes stale, so a claim added on a caller can change
/// which mutants run without changing the properties or the subject.
fn fingerprint(
    cfg: &AdequacyConfig,
    assumed: bool,
    claims: &[(String, MemberRef)],
) -> Option<String> {
    let seed = match cfg.check.seed {
        Seed::Derived => "derived".to_string(),
        Seed::Fixed(s) => format!("fixed:{s}"),
        Seed::Random => return None,
    };
    let mut sorted: Vec<&(String, MemberRef)> = claims.iter().collect();
    sorted.sort();
    let mut bytes = Vec::new();
    for (n, m) in sorted {
        bytes.extend_from_slice(n.as_bytes());
        bytes.push(0);
        bytes.extend_from_slice(&m.hash.0);
        bytes.extend_from_slice(&m.idx.to_le_bytes());
    }
    Some(format!(
        "ops={OPERATORS_VERSION};scoring={SCORING_VERSION};gen={GENERATOR_VERSION};max={};seed={seed};assumed={assumed};claims={}",
        cfg.max_mutants,
        Hash::of(&bytes)
    ))
}

/// The indices of the `max` items picked from `len` at an even stride (all of them when
/// `len <= max`), so a cap still reaches deep into a large definition.
/// Whether a term in `todo` is among the (transitive) dependencies of a property.
fn reaches_todo(
    cb: &Codebase,
    props: &[PropInfo],
    todo: &[alang_store::TodoItem],
) -> Result<bool, Diagnostic> {
    let stale: BTreeSet<&str> = todo
        .iter()
        .filter(|t| t.kind == Kind::Term)
        .map(|t| t.name.as_str())
        .collect();
    if stale.is_empty() {
        return Ok(false);
    }
    let mut seen: BTreeSet<MemberRef> = BTreeSet::new();
    let mut work: Vec<MemberRef> = props.iter().map(|p| p.member).collect();
    while let Some(m) = work.pop() {
        if !seen.insert(m) {
            continue;
        }
        for i in cb.member_dependencies(m)? {
            if i.kind == Kind::Term && stale.contains(i.name.as_str()) {
                return Ok(true);
            }
            work.push(MemberRef {
                hash: i.hash,
                idx: i.idx,
            });
        }
    }
    Ok(false)
}

fn picked(len: usize, max: usize) -> Vec<usize> {
    if len <= max {
        (0..len).collect()
    } else {
        (0..max).map(|i| i * len / max).collect()
    }
}

/// What one mutant did: dropped (did not fit, or equivalent), not run for lack of time, or run.
enum Tried {
    Dropped,
    /// Dropped: `update` refused it.
    Unapplied,
    /// Dropped: it left a definition the properties reach in todo.
    StuckInTodo,
    Unrun,
    Ran {
        killed: bool,
    },
}

/// Mutates `name`'s subject (its spec's definition, or `target` for a law) and reports which
/// mutants its properties fail to kill. Nothing it does to the image persists, except the
/// cached result.
///
/// A requested `cfg.check.trial.halt` ends it early, as if its time ran out: the mutants that
/// ran are scored, the rest are `unrun`, and the incomplete result is not recorded. A halt
/// before the properties passed on the unmutated subject is `check.cancelled`.
pub fn adequacy(
    cb: &mut Codebase,
    name: &str,
    target: Option<&str>,
    cfg: &AdequacyConfig,
) -> Result<Adequacy, Diagnostic> {
    let deadline = Instant::now() + cfg.time;
    let (props, subject_name) = subject(cb, name, target)?;
    baseline(cb, &props, &subject_name, cfg, deadline)?;
    let original = cb.view(&subject_name)?;
    let original_m = MemberRef {
        hash: original.item.hash,
        idx: original.item.idx,
    };
    // A mutant of a definition assumed total carries the claim (re-affirmed in scratch below):
    // without it, every mutant of a non-structural recursion gains `div`, no longer fits a pure
    // spec, and is dropped unscored. A mutant that really diverges is killed by the budget.
    // The same holds for an assumption about a definition the mutant moves (a caller of the
    // subject that is assumed total, say): every claim in force now is re-affirmed in each
    // mutant's scratch once the mutant made it stale, and a mutant never brings back a claim
    // that was already stale.
    let claims: Vec<(String, MemberRef)> = cb
        .assumptions()?
        .into_iter()
        .filter(|a| !a.stale)
        .map(|a| (a.name, a.at))
        .collect();
    let fresh: BTreeSet<String> = claims.iter().map(|(n, _)| n.clone()).collect();
    let assumed = fresh.contains(&subject_name);
    let key = spec_key(&props);
    let config = fingerprint(cfg, assumed, &claims);
    if let Some(config) = &config
        && let Some((trials, json)) = cb.adequacy_record(key, original_m, config)?
        && trials >= cfg.check.trials
        && let Ok(a) = serde_json::from_str::<Adequacy>(&json)
        && a.unrun == 0
    {
        return Ok(a);
    }
    // The stored source has full names and no directives, so the mutant's names resolve the
    // same way in `update` (`view` would show short names under a `namespace` header).
    let stored = cb
        .stored_source(Kind::Term, &subject_name)?
        .unwrap_or_default();
    let def = match parse_program(&stored).as_deref() {
        Ok([TopLevel::Def(d)]) => d.clone(),
        _ => {
            return Err(no_target(
                format!("`{subject_name}` is not a single definition"),
                "adequacy mutates one `def`",
            ));
        }
    };
    let env = cb.env()?;
    let is_spec = props[0].kind == Kind::Spec;
    // A law's target can have a spec of its own. A mutant that no longer conforms to it (a
    // narrower type, or a new effect such as div) could never stand as the definition, so it
    // does not fit here either, just as it is dropped from the spec's run.
    let has_spec = is_spec
        || cb
            .props()?
            .iter()
            .any(|p| p.kind == Kind::Spec && p.target.as_deref() == Some(subject_name.as_str()));
    let all = mutants(&env, &def);
    let chosen = picked(all.len(), cfg.max_mutants);
    let mut seen: BTreeSet<MemberRef> = BTreeSet::new();
    let mut out = Adequacy {
        name: name.to_string(),
        subject: subject_name.clone(),
        killed: 0,
        killed_mutants: Vec::new(),
        run: 0,
        survived: Vec::new(),
        unrun: 0,
        capped: (all.len() - chosen.len()) as u32,
        dropped: 0,
        unapplied: 0,
        stuck_in_todo: 0,
        warning: None,
    };
    for m in chosen.into_iter().map(|i| &all[i]) {
        if stopped(deadline, &cfg.check.trial) {
            out.unrun += 1;
            continue;
        }
        let src = TopLevel::Def(m.def.clone()).to_sexpr().to_string();
        // One scratch per mutant, so each hold of the write lock is short.
        let tried = cb.scratch(|cb| -> Result<Tried, Diagnostic> {
            // An infrastructure failure (say, a locked database) is not a mutant that does not
            // fit: dropping it would inflate the score.
            let fits = |r: Result<_, Vec<Diagnostic>>| match r {
                Ok(u) => Ok(Some(u)),
                Err(ds) => match ds.into_iter().find(|d| d.code.starts_with("internal")) {
                    Some(d) => Err(d),
                    None => Ok(None),
                },
            };
            let Some(u) = fits(cb.update(&subject_name, &src))? else {
                return Ok(Tried::Unapplied);
            };
            let mut todo = u.todo;
            // Re-affirming one claim can move another assumed definition (one that depends on
            // it), so until none is left stale. Each round settles at least the claims nothing
            // stale is upstream of, and dependencies between groups form a DAG, so a chain of
            // claims is at most `fresh.len()` long: the loop always ends by the `break`, never
            // by running out of rounds (checked below in debug builds).
            for _ in 0..=fresh.len() {
                let stale: Vec<String> = todo
                    .iter()
                    .filter(|t| t.kind == Kind::Assumption && fresh.contains(&t.name))
                    .map(|t| t.name.clone())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                if stale.is_empty() {
                    break;
                }
                for n in &stale {
                    let Some(r) = fits(cb.update(n, &format!("(assume-total {n})")))? else {
                        return Ok(Tried::Unapplied);
                    };
                    todo.extend(r.todo);
                }
                // Re-affirming re-checks the dependents, so what still needs work is what the
                // store holds now.
                todo.retain(|t| cb.in_stored_todo(t.kind, &t.name).unwrap_or(true));
            }
            debug_assert!(
                !todo
                    .iter()
                    .any(|t| t.kind == Kind::Assumption && fresh.contains(&t.name)),
                "a mutant's claims kept going stale: {todo:?}"
            );
            // The mutant does not fit when the subject or a property being checked needs work.
            // Other dependents needing work do not matter: a more general mutant can break a
            // caller and still be exactly what the spec should rule out.
            if todo.iter().any(|t| {
                (t.kind == Kind::Term && t.name == subject_name)
                    || props.iter().any(|p| p.kind == t.kind && p.name == t.name)
            }) {
                return Ok(Tried::Dropped);
            }
            let v = cb.view(&subject_name)?;
            let mm = MemberRef {
                hash: v.item.hash,
                idx: v.item.idx,
            };
            if mm == original_m || !seen.insert(mm) {
                return Ok(Tried::Dropped);
            }
            if has_spec {
                let p = cb
                    .props()?
                    .into_iter()
                    .find(|p| p.target.as_deref() == Some(subject_name.as_str()))
                    .ok_or_else(|| Diagnostic::new("internal", "the spec vanished in scratch"))?;
                if !matches!(cb.implementation(&p)?, Implementation::Term(_)) {
                    return Ok(Tried::Dropped);
                }
            }
            // One property at a time, stopping at the first that kills the mutant.
            for p in &props {
                let ccfg = CheckConfig {
                    time: deadline.saturating_duration_since(Instant::now()),
                    prove: None,
                    ..cfg.check.clone()
                };
                for r in check(cb, &Scope::Named(p.name.clone()), &ccfg)? {
                    // A checker bug is not a kill.
                    if let Some(f) = r.fault.as_deref().filter(|f| f.starts_with("internal")) {
                        return Err(Diagnostic::new("internal", f.to_string()));
                    }
                    match r.status {
                        Status::Failed
                        | Status::BudgetExceeded
                        | Status::TypeMismatch
                        | Status::Effectful => {
                            return Ok(Tried::Ran { killed: true });
                        }
                        Status::Unchecked if stopped(deadline, &cfg.check.trial) => {
                            return Ok(Tried::Unrun);
                        }
                        // The subject and properties were healthy and the mutant left them so:
                        // an unchecked property here is a bug, not a mutant that does not fit.
                        Status::Unchecked | Status::Unimplemented => {
                            return Err(Diagnostic::new(
                                "internal",
                                format!(
                                    "`{}` could not be checked against a mutant of `{subject_name}`: {}",
                                    r.property,
                                    r.fault.as_deref().unwrap_or(r.status.as_str())
                                ),
                            ));
                        }
                        Status::Passed => {}
                    }
                }
            }
            // A property that reaches the subject only through a definition the mutant broke
            // (it keeps its old version, in `todo`) never ran the mutant there: not a survivor.
            if reaches_todo(cb, &props, &todo)? {
                return Ok(Tried::StuckInTodo);
            }
            Ok(Tried::Ran { killed: false })
        })??;
        match tried {
            Tried::Dropped => out.dropped += 1,
            Tried::Unapplied => {
                out.dropped += 1;
                out.unapplied += 1;
            }
            Tried::StuckInTodo => {
                out.dropped += 1;
                out.stuck_in_todo += 1;
            }
            Tried::Unrun => out.unrun += 1,
            Tried::Ran { killed } => {
                out.run += 1;
                if killed {
                    out.killed += 1;
                    out.killed_mutants.push(MutantId {
                        path: m.path.clone(),
                        diff: format!("- {}\n+ {}", m.from, m.to),
                    });
                } else {
                    out.survived.push(Survivor {
                        operator: m.operator.to_string(),
                        path: m.path.clone(),
                        mutant_source: src,
                        diff: format!("- {}\n+ {}", m.from, m.to),
                    });
                }
            }
        }
    }
    if out.run == 0 {
        out.warning = Some(if out.unrun > 0 && halted(&cfg.check.trial) {
            "the check was cancelled before any mutant ran".to_string()
        } else if out.unrun > 0 {
            "time ran out before any mutant ran; raise the time budget".to_string()
        } else if out.dropped > 0 {
            format!("no mutant of `{subject_name}` fit, so the score says nothing about the spec")
        } else if out.capped > 0 {
            "max_mutants is 0, so no mutant ran".to_string()
        } else {
            format!("`{subject_name}` has nothing to mutate, so the score says nothing")
        });
    }
    // Only now, outside every scratch: anything written inside one is rolled back. An
    // incomplete result is never reused, so it would only displace a complete one.
    if out.unrun == 0
        && let Some(config) = &config
        && let Ok(json) = serde_json::to_string(&out)
    {
        cb.record_adequacy(key, original_m, config, cfg.check.trials, &json)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::picked;

    #[test]
    fn the_cap_picks_at_an_even_stride() {
        assert_eq!(picked(3, 5), vec![0, 1, 2]);
        assert_eq!(picked(10, 4), vec![0, 2, 5, 7]);
        assert_eq!(picked(1000, 2), vec![0, 500]);
        assert!(picked(7, 0).is_empty());
    }
}

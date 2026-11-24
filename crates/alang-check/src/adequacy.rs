//! Mutation adequacy: how much a spec (or a law, for a chosen definition) constrains its
//! subject. Each mutant of the subject is tried inside its own rolled-back scratch update; a
//! mutant every property still passes "survives" and points at a gap in the spec.

use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use alang_store::{Codebase, Hash, Implementation, Kind, MemberRef, PropInfo};
use alang_syntax::{Diagnostic, TopLevel, parse_program};
use serde::{Deserialize, Serialize};

use crate::mutate::{OPERATORS_VERSION, mutants};
use crate::run::{CheckConfig, Scope, Seed, Status, check};

#[derive(Debug, Clone)]
pub struct AdequacyConfig {
    /// The checks each mutant runs (trials, sizes, per-trial limits, seed). Its `time` is
    /// ignored: each mutant gets what is left of `time` below.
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Adequacy {
    /// The spec's definition or the law.
    pub name: String,
    /// The definition that was mutated.
    pub subject: String,
    pub killed: u32,
    pub run: u32,
    pub survived: Vec<Survivor>,
    /// Mutants not tried because time ran out.
    pub unrun: u32,
    /// Mutants not tried because of `max_mutants`.
    pub capped: u32,
}

fn no_target(msg: String, hint: &str) -> Diagnostic {
    Diagnostic::new("check.no_target", msg).hint(hint)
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
        if !cb.depends_on(Kind::Law, name, t)? {
            return Err(no_target(
                format!(
                    "`{name}` does not depend on `{t}`, so every mutant of `{t}` would survive"
                ),
                "choose a definition the law uses, directly or indirectly",
            ));
        }
        return Ok((props, t.to_string()));
    }
    let t = first.target.clone().unwrap_or_default();
    if target.is_some_and(|x| x != t) {
        return Err(no_target(
            format!("a spec's subject is its own definition, `{t}`"),
            "omit `target` for specs",
        ));
    }
    match cb.implementation(first)? {
        Implementation::Term(_) => Ok((props, t)),
        _ => Err(no_target(
            format!("`{t}` has no implementation that conforms to its spec"),
            "define it (or fix its type) first; `check` shows why",
        )),
    }
}

fn spec_key(props: &[PropInfo]) -> Hash {
    let mut ms: Vec<MemberRef> = props.iter().map(|p| p.member).collect();
    ms.sort();
    let mut bytes = Vec::new();
    for m in ms {
        bytes.extend_from_slice(&m.hash.0);
        bytes.extend_from_slice(&m.idx.to_le_bytes());
    }
    Hash::of(&bytes)
}

/// What a cached result depends on besides the properties, the subject and the trials: the
/// mutant cap, the operator set and the seed. `None` for a random seed, which is never cached.
fn fingerprint(cfg: &AdequacyConfig) -> Option<String> {
    let seed = match cfg.check.seed {
        Seed::Derived => "derived".to_string(),
        Seed::Fixed(s) => format!("fixed:{s}"),
        Seed::Random => return None,
    };
    Some(format!(
        "ops={OPERATORS_VERSION};max={};seed={seed}",
        cfg.max_mutants
    ))
}

/// The indices of the `max` items picked from `len` at an even stride (all of them when
/// `len <= max`), so a cap still reaches deep into a large definition.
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
    Unrun,
    Ran { killed: bool },
}

/// Mutates `name`'s subject (its spec's definition, or `target` for a law) and reports which
/// mutants its properties fail to kill. Nothing it does to the image persists, except the
/// cached result.
pub fn adequacy(
    cb: &mut Codebase,
    name: &str,
    target: Option<&str>,
    cfg: &AdequacyConfig,
) -> Result<Adequacy, Diagnostic> {
    let deadline = Instant::now() + cfg.time;
    let (props, subject_name) = subject(cb, name, target)?;
    let original = cb.view(&subject_name)?;
    let original_m = MemberRef {
        hash: original.item.hash,
        idx: original.item.idx,
    };
    let key = spec_key(&props);
    let config = fingerprint(cfg);
    if let Some(config) = &config
        && let Some((trials, json)) = cb.adequacy_record(key, original_m, config)?
        && trials >= cfg.check.trials
        && let Ok(a) = serde_json::from_str::<Adequacy>(&json)
        && a.unrun == 0
    {
        return Ok(a);
    }
    let def = match parse_program(&original.source).as_deref() {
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
    let all = mutants(&env, &def);
    let chosen = picked(all.len(), cfg.max_mutants);
    let mut seen: BTreeSet<MemberRef> = BTreeSet::new();
    let mut out = Adequacy {
        name: name.to_string(),
        subject: subject_name.clone(),
        killed: 0,
        run: 0,
        survived: Vec::new(),
        unrun: 0,
        capped: (all.len() - chosen.len()) as u32,
    };
    for m in chosen.into_iter().map(|i| &all[i]) {
        if Instant::now() >= deadline {
            out.unrun += 1;
            continue;
        }
        let src = TopLevel::Def(m.def.clone()).to_sexpr().to_string();
        // One scratch per mutant, so each hold of the write lock is short.
        let tried = cb.scratch(|cb| -> Result<Tried, Diagnostic> {
            let u = match cb.update(&subject_name, &src) {
                Ok(u) => u,
                // An infrastructure failure (say, a locked database) is not a mutant that does
                // not fit: dropping it would inflate the score.
                Err(ds) => {
                    return match ds.into_iter().find(|d| d.code.starts_with("internal")) {
                        Some(d) => Err(d),
                        None => Ok(Tried::Dropped),
                    };
                }
            };
            if !u.todo.is_empty() {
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
            if is_spec {
                let p = cb
                    .props()?
                    .into_iter()
                    .find(|p| p.target.as_deref() == Some(subject_name.as_str()))
                    .ok_or_else(|| Diagnostic::new("internal", "the spec vanished in scratch"))?;
                if !matches!(cb.implementation(&p)?, Implementation::Term(_)) {
                    return Ok(Tried::Dropped);
                }
            }
            let ccfg = CheckConfig {
                time: deadline.saturating_duration_since(Instant::now()),
                ..cfg.check.clone()
            };
            let rs = check(cb, &Scope::Named(name.to_string()), &ccfg)?;
            // A checker bug is not a kill.
            if let Some(f) = rs
                .iter()
                .filter_map(|r| r.fault.as_deref())
                .find(|f| f.starts_with("internal"))
            {
                return Err(Diagnostic::new("internal", f.to_string()));
            }
            if rs.iter().any(|r| r.status == Status::Unchecked) {
                return Ok(if Instant::now() >= deadline {
                    Tried::Unrun
                } else {
                    Tried::Dropped
                });
            }
            Ok(Tried::Ran {
                killed: rs.iter().any(|r| {
                    matches!(
                        r.status,
                        Status::Failed | Status::BudgetExceeded | Status::TypeMismatch
                    )
                }),
            })
        })??;
        match tried {
            Tried::Dropped => {}
            Tried::Unrun => out.unrun += 1,
            Tried::Ran { killed } => {
                out.run += 1;
                if killed {
                    out.killed += 1;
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

//! Replaying a property's most recent failure as a paused debug session (debugger spec §2, A19).

use alang_interp::Config;
use alang_interp::debug::Args;
use alang_lower::Program;
use alang_store::{Codebase, Implementation, MemberRef};
use alang_syntax::Diagnostic;

use crate::harness::{CtorIds, Harness, word};
use crate::run::{CheckConfig, extra_data, param_types};
use crate::val::{Val, args_from_json};

/// What `debug_start {replay}` runs (A19): the property's harness program, applied to the
/// failing input.
pub struct Replay {
    pub prog: Program,
    pub args: Vec<Val>,
    pub config: Config,
    pub prop: MemberRef,
    pub implementation: Option<MemberRef>,
    /// The recorded failure (`code: message`, or None for `false`).
    pub fault: Option<String>,
    ctors: CtorIds,
}

impl Replay {
    /// The arguments, built in a session's heap with this program's constructor ids.
    pub fn args_builder(&self) -> Args {
        let args = self.args.clone();
        let ctors = self.ctors.clone();
        Box::new(move |heap| args.iter().map(|a| word(heap, &ctors, a)).collect())
    }
}

fn no_failure(message: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::new("debug.no_failure", message)
            .hint("`check` the property first; only a failing check can be replayed"),
    ]
}

/// The most recent failing trial of `property` (a spec's `target/prop`, or a law) against
/// `implementation` (a term's name; by default the spec's current definition, or none for a
/// law). `debug.no_failure` when the property has no failing record (or no remembered input of
/// its arity); `store.not_found` for an unknown property or implementation.
pub fn replay(
    cb: &Codebase,
    property: &str,
    implementation: Option<&str>,
) -> Result<Replay, Vec<Diagnostic>> {
    let p = cb
        .props()
        .map_err(|d| vec![d])?
        .into_iter()
        .find(|p| p.name == property)
        .ok_or_else(|| {
            vec![
                Diagnostic::new(
                    "store.not_found",
                    format!("`{property}` is not a law or a property"),
                )
                .hint("`ls` lists properties (`name/prop`) and laws"),
            ]
        })?;
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let imp = match implementation {
        Some(name) => {
            let (hash, idx) = cx.resolver().term(name).ok_or_else(|| {
                vec![Diagnostic::new(
                    "store.not_found",
                    format!("nothing is named `{name}`"),
                )]
            })?;
            Some(MemberRef { hash, idx })
        }
        None => match cb.implementation(&p).map_err(|d| vec![d])? {
            Implementation::Law => None,
            Implementation::Term(m) => Some(m),
            Implementation::Missing => {
                return Err(no_failure(format!(
                    "`{property}` cannot have failed: `{}` has no definition",
                    p.target.as_deref().unwrap_or_default()
                )));
            }
            Implementation::Mismatch { .. } => {
                return Err(no_failure(format!(
                    "`{property}` cannot have failed: `{}`'s type does not conform to its spec",
                    p.target.as_deref().unwrap_or_default()
                )));
            }
        },
    };
    let record = cb
        .check_record(p.member, imp)
        .map_err(|d| vec![d])?
        .filter(|r| r.status == "failed")
        .ok_or_else(|| no_failure(format!("`{property}` has no failing check")))?;
    let tys = param_types(cb, &cx, &p)
        .map_err(|d| vec![d])?
        .ok_or_else(|| {
            no_failure(format!(
                "`{property}`'s types are out of date, so its failure cannot be replayed"
            ))
        })?;
    let args = cb
        .counterexamples(p.member)
        .map_err(|d| vec![d])?
        .iter()
        .rev()
        .filter_map(|s| args_from_json(s))
        .find(|a| a.len() == tys.len())
        .ok_or_else(|| {
            no_failure(format!(
                "`{property}`'s failure has no remembered input to replay (it failed before running)"
            ))
        })?;
    let config = Config {
        seed: record.seed,
        ..CheckConfig::default().trial
    };
    let extra = extra_data(&cx, &tys);
    let (prog, ctors) = Harness::new(cb, &cx, p.member, imp, &extra, &config)?.into_parts();
    Ok(Replay {
        prog,
        args,
        config,
        prop: p.member,
        implementation: imp,
        fault: record.fault,
        ctors,
    })
}

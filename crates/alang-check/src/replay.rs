//! Replaying a property's most recent failure as a paused debug session (debugger spec §2, A19).

use std::sync::Arc;

use alang_interp::Config;
use alang_interp::debug::Args;
use alang_lower::Program;
use alang_store::{Codebase, Implementation, MemberRef, RoundTrip};
use alang_syntax::Diagnostic;

use crate::harness::{Builders, Harness, build_all};
use crate::run::{CheckConfig, extra_data, param_types};
use crate::val::{Val, args_from_json};

/// What `debug_start {replay}` runs (A19): the property's harness program, applied to the
/// failing input, under the interpreter limits and scheduler seed check's trials run with.
pub struct Replay {
    pub prog: Arc<Program>,
    pub args: Vec<Val>,
    pub config: Config,
    pub prop: MemberRef,
    pub implementation: Option<MemberRef>,
    /// The recorded failure (`code: message`, or None for `false`).
    pub fault: Option<String>,
    builders: Arc<Builders>,
}

// A replay is built on the MCP worker and handed to a session thread.
const _: () = {
    const fn send<T: Send>() {}
    send::<Replay>();
};

impl Replay {
    /// The arguments, built in a session's heap with this program's constructor ids (and its
    /// generate-via functions, run in the session's entry task).
    pub fn args_builder(&self) -> Args {
        let args = self.args.clone();
        let builders = self.builders.clone();
        Box::new(move |inputs| build_all(inputs, &builders, &args))
    }
}

fn no_failure(message: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::new("debug.no_failure", message)
            .hint("`check` the property first; only a failing check can be replayed"),
    ]
}

fn not_found(message: String) -> Vec<Diagnostic> {
    vec![
        Diagnostic::new("store.not_found", message)
            .hint("`ls` lists properties (`name/prop`) and laws"),
    ]
}

/// The most recent failing trial of `property` (a spec's `target/prop`, or a law) against
/// `implementation` (a term's name; by default the spec's current definition; a law takes
/// none). `debug.no_failure` when the property has no failing record, or the record has no
/// input that is still remembered; `store.not_found` for an unknown property or implementation.
///
/// Departs from the letter of A19 so that the replay is the failing trial: the input is the
/// record's own counterexample (not merely the newest remembered input of the right arity,
/// which may belong to another implementation or an older failure), and the run uses the trial
/// config unchanged (the record's seed seeds input generation, not the interpreter's scheduler).
pub fn replay(
    cb: &Codebase,
    property: &str,
    implementation: Option<&str>,
) -> Result<Replay, Vec<Diagnostic>> {
    // A round-trip law (A8) is found by its type.
    let round_trip = |t: &str| property.strip_suffix("/round-trip") == Some(t);
    let Some(p) = cb
        .props()
        .map_err(|d| vec![d])?
        .into_iter()
        .chain(
            cb.known_via_laws(&round_trip)
                .map_err(|d| vec![d])?
                .into_iter()
                .filter_map(RoundTrip::law),
        )
        .find(|p| p.name == property)
    else {
        // A requires row has no failure of its own to replay (V6 A16).
        return Err(
            match crate::run::requires_row(cb, property).map_err(|d| vec![d])? {
                Some(d) => vec![d],
                None => not_found(format!("`{property}` is not a law or a property")),
            },
        );
    };
    if p.target.is_none() && implementation.is_some() {
        return Err(no_failure(format!(
            "`{property}` is a law; it takes no implementation"
        )));
    }
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let imp = match implementation {
        Some(name) => {
            let (hash, idx) = cx
                .resolver()
                .term(name)
                .ok_or_else(|| not_found(format!("nothing is named `{name}`")))?;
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
            // Check never runs an effectful implementation, so there is no trial to replay.
            Implementation::Effectful { reason, .. } => {
                return Err(no_failure(format!(
                    "`{property}` cannot have failed: it is not run ({reason})"
                )));
            }
        },
    };
    let record = cb
        .check_record(p.member, imp)
        .map_err(|d| vec![d])?
        .filter(|r| r.status == "failed")
        .ok_or_else(|| no_failure(format!("`{property}` has no failing check")))?;
    let failed_before = || {
        no_failure(format!(
            "`{property}` failed before running a trial, so there is no input to replay"
        ))
    };
    let recorded: Vec<String> = record
        .counterexample
        .as_deref()
        .and_then(|s| serde_json::from_str(s).ok())
        .ok_or_else(failed_before)?;
    let tys = param_types(cb, &cx, &p)
        .map_err(|d| vec![d])?
        .ok_or_else(|| {
            no_failure(format!(
                "`{property}`'s types are out of date, so its failure cannot be replayed"
            ))
        })?;
    // The record keeps the inputs only as sources; the remembered input with those sources is
    // the one to build.
    let args = cb
        .counterexamples(p.member)
        .map_err(|d| vec![d])?
        .iter()
        .rev()
        .filter_map(|s| args_from_json(s))
        .find(|a| a.len() == tys.len() && a.iter().map(Val::source).eq(recorded.iter().cloned()))
        .ok_or_else(|| {
            no_failure(format!(
                "`{property}`'s failing input is no longer remembered, so it cannot be replayed"
            ))
        })?;
    // Exactly what each of check's trials runs under (`Harness::run` only shortens the timeout
    // to the call's deadline, and a replay has none).
    let config = CheckConfig::default().trial;
    let extra = extra_data(&cx, &tys);
    let harness = Harness::new(cb, &cx, p.member, imp, &extra, &config)?;
    // The input was remembered when the type had another generate-via (a twin now ranks first,
    // A1.5): check generates it the current way, so the failure is found again there.
    if let Some(((hash, idx), name)) = harness.unbuildable(&args) {
        let ty = cb
            .data_name(&hash, idx)
            .unwrap_or_else(|_| format!("#{}", hash.short()));
        return Err(vec![
            Diagnostic::new(
                "debug.no_failure",
                format!(
                    "`{property}`'s recorded input was built through `{name}`, a generate-via `{ty}` no longer has, so it cannot be replayed"
                ),
            )
            .hint(format!(
                "`check` `{property}` again: it generates `{ty}` through its current generate-via, and a failure it finds can be replayed"
            )),
        ]);
    }
    let (prog, builders) = harness.into_parts();
    Ok(Replay {
        prog: Arc::new(prog),
        args,
        config,
        prop: p.member,
        implementation: imp,
        fault: record.fault,
        builders: Arc::new(builders),
    })
}

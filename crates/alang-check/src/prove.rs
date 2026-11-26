//! Proving properties with an SMT solver (V5): the plain query, the mandatory replay of every
//! `sat` model in the interpreter, and the mismatch report when the two disagree.
//!
//! mono, the encoder, model decoding and deep [`Val`]s recurse, so everything here runs on a
//! thread with an [`alang_smt::STACK`]-sized stack: [`prove_one`] (and, from Task 7, `check`
//! with `prove`) spawns one with [`on_stack`] and runs the whole property there, codebase,
//! harness and solver included. A [`Codebase`] is `Send` but not `Sync`, so the solver-side work
//! cannot be sent alone to a worker thread while the caller keeps the codebase.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use alang_smt::{Answer, Query, Sexp, Solver, SolverSpec, decode, encode, mono, query};
use alang_store::{Codebase, EvalContext, Implementation, MemberRef, PropInfo};
use alang_syntax::{Diagnostic, Expr, Form};

use crate::generate::Gen;
use crate::harness::{Harness, Trial};
use crate::run::{
    CheckConfig, extra_data, param_types, recordable, result, shrink_failure, to_record, verdict,
};
use crate::smtval::CtorNames;
use crate::val::{Val, args_json};

/// The outcome of proving one property (A13).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proof {
    pub status: ProofStatus,
    /// "smt" or "induction on xs" (input names from the property's source, else "input 2").
    pub method: Option<String>,
    /// "z3 5.4.1".
    pub solver: Option<String>,
    /// Assumed-total functions the proof rests on, sorted. Empty: a fully checked proof.
    pub assumptions: Vec<String>,
    /// Why it was not proved (not_attempted/unknown/timeout/no_solver), or the mismatch.
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofStatus {
    Proved,
    Refuted,
    Unknown,
    Timeout,
    NotAttempted,
    NoSolver,
}

impl ProofStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            ProofStatus::Proved => "proved",
            ProofStatus::Refuted => "refuted",
            ProofStatus::Unknown => "unknown",
            ProofStatus::Timeout => "timeout",
            ProofStatus::NotAttempted => "not_attempted",
            ProofStatus::NoSolver => "no_solver",
        }
    }
}

/// The per-property budget's environment override, in milliseconds (A17).
const TIME_ENV: &str = "ALANG_SMT_TIME_MS";
/// Where a mismatch's query is saved (A18).
const DUMP_ENV: &str = "ALANG_SMT_DUMP";
const DEFAULT_TIME: Duration = Duration::from_millis(2000);

#[derive(Debug, Clone)]
pub struct ProveConfig {
    /// Per-property wall-clock budget (A17).
    pub time: Duration,
    /// Overrides ALANG_SMT (A20).
    pub solver: Option<String>,
    /// Encodes `+` wrongly, for the mismatch test (A22).
    #[doc(hidden)]
    pub sabotage: bool,
    /// Overrides ALANG_SMT_DUMP (A18): where a mismatch's query is saved.
    #[doc(hidden)]
    pub dump: Option<PathBuf>,
}

impl Default for ProveConfig {
    /// `time` from `ALANG_SMT_TIME_MS` when it is a positive integer, else 2000 ms.
    fn default() -> Self {
        let time = std::env::var(TIME_ENV)
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&ms| ms > 0)
            .map_or(DEFAULT_TIME, Duration::from_millis);
        ProveConfig {
            time,
            solver: None,
            sabotage: false,
            dump: None,
        }
    }
}

/// One `check` call's solver, started the first time a property needs it.
pub(crate) struct Prover {
    cfg: ProveConfig,
    /// `None` until first needed; then the solver, or the no-solver reason (A20).
    solver: Option<Result<Solver, String>>,
}

/// What one attempt gave.
#[derive(Debug)]
pub(crate) enum Attempt {
    Proved {
        method: String,
        solver: String,
        assumed: Vec<(String, MemberRef)>,
    },
    /// A replayed failing input, before shrinking, and its trial.
    Refuted {
        args: Vec<Val>,
        trial: Trial,
    },
    Mismatch(String),
    Unknown(String),
    Timeout(String),
    NotAttempted(String),
    NoSolver(String),
}

/// A20's no-solver reason for `why`.
fn no_solver(why: &str) -> String {
    format!(
        "no SMT solver: {why}; install z3 (`mise install`, or `brew install z3`) or set ALANG_SMT to its path"
    )
}

fn start(choice: Option<&str>) -> Result<Solver, String> {
    match SolverSpec::resolve(choice) {
        Ok(None) => Err("no SMT solver: ALANG_SMT=none".into()),
        Ok(Some(spec)) => Solver::start(&spec).map_err(|e| no_solver(&e)),
        Err(why) => Err(no_solver(&why)),
    }
}

impl Prover {
    pub(crate) fn new(cfg: ProveConfig) -> Prover {
        Prover { cfg, solver: None }
    }

    fn solver(&mut self) -> Result<&mut Solver, String> {
        let s = self
            .solver
            .get_or_insert_with(|| start(self.cfg.solver.as_deref()));
        match s {
            Ok(s) => Ok(s),
            Err(why) => Err(why.clone()),
        }
    }

    /// The running solver's label, starting it if need be; None without a solver.
    pub(crate) fn label(&mut self) -> Option<String> {
        self.solver().ok().map(|s| s.label().to_string())
    }

    /// Tries to prove `p` (against `implementation`, for a spec) before `deadline`, within the
    /// per-property budget. `harness` runs `p` as `check` does; `names` are `cx`'s constructor
    /// names. Must run on a [`alang_smt::STACK`]-sized stack (see the module docs).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn attempt(
        &mut self,
        cb: &Codebase,
        names: &CtorNames,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        harness: &Harness,
        deadline: Instant,
    ) -> Attempt {
        let prog = match mono::property(cb, p.member, &p.name, implementation) {
            Ok(prog) => prog,
            Err(mono::NotAttempted(why)) => return Attempt::NotAttempted(why),
        };
        let time = self.cfg.time;
        let options = encode::Options {
            sabotage: self.cfg.sabotage,
        };
        let solver = match self.solver() {
            Ok(s) => s,
            Err(why) => return Attempt::NoSolver(why),
        };
        let budget = time.min(deadline.saturating_duration_since(Instant::now()));
        if budget.is_zero() {
            return Attempt::Timeout("out of time for this call".into());
        }
        let enc = encode::encode(&prog, options);
        // Task 6 gives the plain query a quarter of the budget when there is an induction
        // candidate; until then it gets all of it.
        let q = query::plain(&enc);
        let reply = solver.query(&q, budget);
        match reply.answer {
            Answer::Unsat => Attempt::Proved {
                method: "smt".into(),
                solver: solver.label().to_string(),
                assumed: prog.assumed.clone(),
            },
            Answer::Sat => {
                let values = reply.values.unwrap_or_default();
                self.replay(cb, names, p, harness, &prog, &enc, &q, &values)
            }
            Answer::Unknown(why) => Attempt::Unknown(why),
            Answer::Timeout => Attempt::Timeout(format!(
                "the solver ran out of time ({} ms)",
                budget.as_millis()
            )),
        }
    }

    /// Replays a `sat` model in the interpreter (spec §5.1): a real failure refutes `p`; a
    /// pass means the encoding is wrong (A18).
    #[allow(clippy::too_many_arguments)]
    fn replay(
        &self,
        cb: &Codebase,
        names: &CtorNames,
        p: &PropInfo,
        harness: &Harness,
        prog: &mono::Program,
        enc: &encode::Encoded,
        q: &Query,
        values: &[Sexp],
    ) -> Attempt {
        if values.len() != prog.params.len() {
            return Attempt::Unknown(format!(
                "internal: cannot decode the solver's model: {} values for {} inputs",
                values.len(),
                prog.params.len()
            ));
        }
        let args = match prog
            .params
            .iter()
            .zip(values)
            .map(|(t, v)| decode::decode(prog, enc, t, v).and_then(|s| names.to_val(&s)))
            .collect::<Result<Vec<Val>, String>>()
        {
            Ok(args) => args,
            Err(m) => {
                let m = m.strip_prefix("internal: ").unwrap_or(&m);
                return Attempt::Unknown(format!(
                    "internal: cannot decode the solver's model: {m}"
                ));
            }
        };
        let trial = harness.run(&args, Instant::now() + harness.trial_timeout());
        match trial {
            Trial::Fail(_) => Attempt::Refuted { args, trial },
            Trial::Pass => Attempt::Mismatch(self.mismatch(cb, p, &args, q, values)),
            Trial::Budget(_) => Attempt::Unknown(
                "the solver's counterexample ran out of budget when replayed".into(),
            ),
        }
    }

    /// A18's message for a model of `p` that passes when run, saving the query when a dump
    /// directory is set.
    fn mismatch(
        &self,
        cb: &Codebase,
        p: &PropInfo,
        args: &[Val],
        q: &Query,
        values: &[Sexp],
    ) -> String {
        let inputs = param_names(cb, p, args.len())
            .iter()
            .zip(args)
            .map(|(n, v)| format!("{n} = {}", v.source()))
            .collect::<Vec<_>>();
        let inputs = if inputs.is_empty() {
            "no inputs".to_string()
        } else {
            inputs.join(", ")
        };
        let mut msg = format!(
            "the solver's counterexample ({inputs}) passes when run, so the SMT encoding is wrong (an alang bug); proof abandoned"
        );
        let dir = self.cfg.dump.clone().or_else(|| {
            std::env::var_os(DUMP_ENV)
                .filter(|d| !d.is_empty())
                .map(PathBuf::from)
        });
        match dir {
            Some(dir) => match dump(&dir, &p.name, q, values) {
                Ok(path) => {
                    let _ = write!(msg, "; SMT saved to {}", path.display());
                }
                Err(e) => {
                    let _ = write!(
                        msg,
                        "; the SMT could not be saved in {}: {e}",
                        dir.display()
                    );
                }
            },
            None => msg.push_str("; set ALANG_SMT_DUMP=DIR to save it"),
        }
        msg
    }
}

/// Writes `q`'s full script, ready to run, and the model (as `;` comments) to
/// `DIR/<property with / and . as _>-<unix ms>.smt2` (A18).
fn dump(dir: &Path, property: &str, q: &Query, values: &[Sexp]) -> std::io::Result<PathBuf> {
    std::fs::create_dir_all(dir)?;
    let ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis());
    let path = dir.join(format!("{}-{ms}.smt2", property.replace(['/', '.'], "_")));
    let mut text = format!(
        "; {property}: the solver's counterexample passes when run (check.smt_mismatch)\n{}",
        q.script
    );
    text.push_str("(check-sat)\n");
    if !q.values.is_empty() {
        let _ = writeln!(text, "(get-value ({}))", q.values.join(" "));
    }
    text.push_str("; the model:\n");
    for (x, v) in q.values.iter().zip(values) {
        let _ = writeln!(text, "; {x} = {}", v.to_string().replace('\n', "\n; "));
    }
    std::fs::write(&path, text)?;
    Ok(path)
}

/// The names of `p`'s `n` inputs, from its stored source (a law's `fn`, or a spec row's
/// `prop`'s `fn`, whose parameters are only the inputs: the subject is not one of them),
/// falling back to `input N` (1-based) where there is none.
pub(crate) fn param_names(cb: &Codebase, p: &PropInfo, n: usize) -> Vec<String> {
    let named = cb
        .stored_source(p.kind, &p.name)
        .ok()
        .flatten()
        .and_then(|src| source_params(&src))
        .unwrap_or_default();
    (0..n)
        .map(|i| match named.get(i) {
            Some(x) if x != "_" => x.clone(),
            _ => format!("input {}", i + 1),
        })
        .collect()
}

/// The parameters of the property function in one stored form.
fn source_params(src: &str) -> Option<Vec<String>> {
    let forms = alang_syntax::parse_forms(src).ok()?;
    let mut e = match forms.first()? {
        Form::Law(l) => &l.body,
        Form::Spec(s) => &s.props.first()?.body,
        _ => return None,
    };
    while let Expr::The(_, inner) = e {
        e = inner;
    }
    match e {
        Expr::Fn(params, _) => Some(params.clone()),
        _ => None,
    }
}

/// Runs `f` on a scoped thread with an [`alang_smt::STACK`]-sized stack, so it may borrow the
/// caller's (`Send`) codebase; a panic in `f` is resumed here.
pub(crate) fn on_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(alang_smt::STACK)
            .spawn_scoped(s, f)
            .expect("a thread can be spawned")
            .join()
            .unwrap_or_else(|p| std::panic::resume_unwind(p))
    })
}

fn proof(status: ProofStatus, solver: Option<String>, reason: Option<String>) -> Proof {
    Proof {
        status,
        method: None,
        solver,
        assumptions: Vec::new(),
        reason,
    }
}

/// Proves the property or law `name` alone, without sampling it first: the harness is built
/// as `check` builds it, and a refutation is shrunk, remembered and recorded as `check`
/// records a failure, so `cached` shows it. For tests until `check` takes `prove` (Task 7).
#[doc(hidden)]
pub fn prove_one(cb: &mut Codebase, name: &str, cfg: ProveConfig) -> Proof {
    on_stack(move || {
        prove_here(cb, name, cfg).unwrap_or_else(|d| {
            proof(
                ProofStatus::Unknown,
                None,
                Some(format!("internal: {}: {}", d.code, d.message)),
            )
        })
    })
}

fn prove_here(cb: &mut Codebase, name: &str, cfg: ProveConfig) -> Result<Proof, Diagnostic> {
    let not_attempted = |why: String| Ok(proof(ProofStatus::NotAttempted, None, Some(why)));
    let p = cb
        .props()?
        .into_iter()
        .find(|p| p.name == name)
        .ok_or_else(|| Diagnostic::new("store.not_found", format!("no property `{name}`")))?;
    let implementation = match cb.implementation(&p)? {
        Implementation::Law => None,
        Implementation::Term(m) => Some(m),
        other => return not_attempted(format!("it cannot run: {other:?}")),
    };
    let cx: EvalContext = cb.eval_context()?;
    let names = CtorNames::new(&cx);
    let check = CheckConfig::default();
    let Some(tys) = param_types(cb, &cx, &p)? else {
        return not_attempted("its types are out of date; see `todo`".into());
    };
    let extra = extra_data(&cx, &tys);
    let harness = match Harness::new(cb, &cx, p.member, implementation, &extra, &check.trial) {
        Ok(h) => h,
        Err(ds) => {
            let why = ds
                .first()
                .map_or_else(String::new, |d| format!("{}: {}", d.code, d.message));
            return not_attempted(format!("it does not lower: {why}"));
        }
    };
    let mut prover = Prover::new(cfg.clone());
    let deadline = Instant::now() + cfg.time;
    let a = prover.attempt(cb, &names, &p, implementation, &harness, deadline);
    Ok(match a {
        Attempt::Proved {
            method,
            solver,
            assumed,
        } => {
            let mut assumptions: Vec<String> = assumed.into_iter().map(|(n, _)| n).collect();
            assumptions.sort();
            assumptions.dedup();
            Proof {
                status: ProofStatus::Proved,
                method: Some(method),
                solver: Some(solver),
                assumptions,
                reason: None,
            }
        }
        Attempt::Refuted { args, trial } => {
            let g = Gen::new(cx.env(), cx.resolver(), &tys);
            let until = Instant::now() + check.time;
            let (small, last) = shrink_failure(&g, &tys, &harness, args, trial, &check, until);
            let (status, fault) = verdict(last);
            cb.remember_counterexample(p.member, &args_json(&small))?;
            let mut r = result(&p, status, fault, 0, 0);
            r.counterexample = Some(small.iter().map(Val::source).collect());
            if recordable(&r) {
                cb.record_check(&to_record(&p, implementation, &r))?;
            }
            Proof {
                method: Some("smt".into()),
                ..proof(ProofStatus::Refuted, prover.label(), None)
            }
        }
        Attempt::Mismatch(m) => proof(ProofStatus::Unknown, prover.label(), Some(m)),
        Attempt::Unknown(m) => proof(ProofStatus::Unknown, prover.label(), Some(m)),
        Attempt::Timeout(m) => proof(ProofStatus::Timeout, prover.label(), Some(m)),
        Attempt::NotAttempted(m) => proof(ProofStatus::NotAttempted, None, Some(m)),
        Attempt::NoSolver(m) => proof(ProofStatus::NoSolver, None, Some(m)),
    })
}

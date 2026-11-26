//! Proving properties with an SMT solver (V5): the plain query, structural induction when it is
//! undecided (A19), the mandatory replay of every plain `sat` model in the interpreter, and the
//! mismatch report when the two disagree.
//!
//! mono, the encoder, model decoding and deep [`Val`]s recurse, so everything here runs on a
//! thread with an [`alang_smt::STACK`]-sized stack: [`prove_one`] (and `check` with `prove`,
//! A1) spawns one with [`alang_smt::on_stack`] and runs the whole property there, codebase,
//! harness and solver included. A [`Codebase`] is `Send` but not `Sync`, so the solver-side work
//! cannot be sent alone to a worker thread while the caller keeps the codebase.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use alang_smt::{
    Answer, Flavour, Query, Reply, Sexp, Solver, SolverSpec, decode, encode, mono, query,
};
use alang_store::{Codebase, MemberRef, PropInfo};
use alang_syntax::{Diagnostic, Expr, Form};

use crate::generate::Gen;
use crate::harness::{Harness, Trial};
use crate::run::{
    CheckConfig, Status, extra_data, param_types, recordable, result, runnable, shrink_failure,
    to_record, verdict,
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

/// The per-property budget for an `ALANG_SMT_TIME_MS` value: a positive integer of
/// milliseconds, else 2000 ms (A17).
fn time_from(setting: Option<&str>) -> Duration {
    setting
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&ms| ms > 0)
        .map_or(DEFAULT_TIME, Duration::from_millis)
}

impl Default for ProveConfig {
    /// `time` from `ALANG_SMT_TIME_MS` (see [`time_from`]).
    fn default() -> Self {
        ProveConfig {
            time: time_from(std::env::var(TIME_ENV).ok().as_deref()),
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

/// The solver in `slot`, starting it (from `choice`, A20) the first time.
fn solver_in<'s>(
    slot: &'s mut Option<Result<Solver, String>>,
    choice: Option<&str>,
) -> Result<&'s mut Solver, String> {
    match slot.get_or_insert_with(|| start(choice)) {
        Ok(s) => Ok(s),
        Err(why) => Err(why.clone()),
    }
}

impl Prover {
    pub(crate) fn new(cfg: ProveConfig) -> Prover {
        Prover { cfg, solver: None }
    }

    /// The solver's label if it has been started; never starts it.
    pub(crate) fn running_label(&self) -> Option<&str> {
        match &self.solver {
            Some(Ok(s)) => Some(s.label()),
            _ => None,
        }
    }

    /// Tries to prove `p` (against `implementation`, for a spec) within the per-property
    /// budget and before the call's `deadline`. `harness` runs `p` as `check` does; `names` are
    /// the call's constructor names. Must run on an [`alang_smt::STACK`]-sized stack.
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
        let Prover { cfg, solver } = self;
        let solver = match solver_in(solver, cfg.solver.as_deref()) {
            Ok(s) => s,
            Err(why) => return Attempt::NoSolver(why),
        };
        // The whole property's deadline (A17): its budget, capped by the call's.
        let until = Instant::now()
            .checked_add(cfg.time)
            .map_or(deadline, |t| t.min(deadline));
        let remaining = || until.saturating_duration_since(Instant::now());
        if remaining().is_zero() {
            return Attempt::Timeout("out of time for this call".into());
        }
        let enc = encode::encode(
            &prog,
            encode::Options {
                sabotage: cfg.sabotage,
            },
        );
        // A1: a division site is admitted only once its definedness obligation is unsat:
        // `bvsdiv` by zero is defined in SMT, so a proof over it could hide a fault.
        let obligations = query::definedness(&prog, &enc);
        let n = obligations.len();
        for (i, o) in obligations.iter().enumerate() {
            // A1 + A17: an equal share of what remains, the plain query counting as one more.
            let share = share(solver.flavour(), remaining() / (n - i + 1) as u32);
            let cause = match solver.query(&o.query, share).answer {
                Answer::Unsat => continue,
                Answer::Sat => String::new(),
                Answer::Timeout => " (the solver ran out of time)".into(),
                Answer::Unknown(why) => format!(" (the solver could not decide: {why})"),
            };
            return Attempt::NotAttempted(format!(
                "possible division by zero at {}{cause}",
                prog.sites[o.site].path
            ));
        }
        let job = Job {
            cb,
            names,
            p,
            harness,
            prog: &prog,
            enc: &enc,
            query: query::plain(&enc),
        };
        // A17: the obligations' extra slot is everything after them. Of that, the plain query
        // gets a quarter when there is an induction candidate, else all of it; the candidates'
        // cases share what the plain query leaves.
        let candidates = query::candidates(&prog);
        let budget = if candidates.is_empty() {
            remaining()
        } else {
            remaining() / 4
        };
        let reply = solver.query(&job.query, budget);
        let timed_out = reply.answer == Answer::Timeout;
        let last = match job.plain_outcome(cfg, solver.label(), reply, budget) {
            Attempt::Unknown(why) | Attempt::Timeout(why) if !candidates.is_empty() => why,
            done => return done,
        };
        let inputs = param_names(cb, p, prog.params.len());
        // Each candidate's cases are built only when it is tried.
        let tries = candidates
            .into_iter()
            .map(|i| (inputs[i].clone(), query::induction(&prog, &enc, i)));
        match induct(
            tries,
            |q, t| solver.query(q, t).answer,
            remaining,
            timed_out,
            last,
        ) {
            Ok(method) => Attempt::Proved {
                method,
                solver: solver.label().to_string(),
                assumed: prog.assumed.clone(),
            },
            Err(not) => not,
        }
    }
}

/// A17: a property that is not proved is a timeout only when some query timed out and less
/// than this remains of its budget.
const TIMEOUT_MARGIN: Duration = Duration::from_millis(50);

/// Structural induction (spec §5.2, A19) after a plain query that was not decided (`timed_out`
/// says whether it timed out, `last` is its reason). `tries` are the candidates in order, each
/// as its input's name and its cases; `run` answers a query within a timeout, and each case
/// gets all that `remaining` says is left (A17).
///
/// A candidate whose every case is `unsat` proves the property: `Ok("induction on NAME")`.
/// Otherwise the first case that isn't moves on to the next candidate, with the reason
/// `induction on NAME: case C: sat|unknown|timeout`. A `sat` is never a counterexample (spec
/// §5.2: the hypotheses may just be too weak), so its model is never asked for, and the result
/// is never a refutation: with no candidate proved it is `Timeout` when some query timed out
/// and less than [`TIMEOUT_MARGIN`] remains, else `Unknown`, with the last reason (A17).
fn induct(
    tries: impl IntoIterator<Item = (String, Vec<query::Case>)>,
    mut run: impl FnMut(&Query, Duration) -> Answer,
    remaining: impl Fn() -> Duration,
    mut timed_out: bool,
    mut last: String,
) -> Result<String, Attempt> {
    'candidates: for (name, cases) in tries {
        // A candidate always has cases; none would prove nothing.
        let mut proved = !cases.is_empty();
        for case in cases {
            let budget = remaining();
            let answer = if budget.is_zero() {
                Answer::Timeout
            } else {
                run(&case.query, budget)
            };
            let what = match answer {
                Answer::Unsat => continue,
                Answer::Sat => "sat",
                Answer::Unknown(_) => "unknown",
                Answer::Timeout => {
                    timed_out = true;
                    "timeout"
                }
            };
            last = format!("induction on {name}: case {}: {what}", case.ctor);
            proved = false;
            if remaining().is_zero() {
                break 'candidates;
            }
            break;
        }
        if proved {
            return Ok(format!("induction on {name}"));
        }
    }
    Err(if timed_out && remaining() < TIMEOUT_MARGIN {
        Attempt::Timeout(last)
    } else {
        Attempt::Unknown(last)
    })
}

/// cvc5's per-query limit is a command-line flag, so each new limit restarts it: its shares
/// are rounded down to this bucket.
const CVC5_BUCKET: Duration = Duration::from_millis(100);

/// The timeout an obligation's `share` of the budget becomes for `flavour`: itself for z3;
/// for cvc5, rounded down to a multiple of [`CVC5_BUCKET`], and at least one bucket.
fn share(flavour: Flavour, share: Duration) -> Duration {
    match flavour {
        Flavour::Z3 => share,
        Flavour::Cvc5 => {
            let b = CVC5_BUCKET.as_millis();
            Duration::from_millis(((share.as_millis() / b).max(1) * b) as u64)
        }
    }
}

/// One encoded property and what its models are replayed with.
struct Job<'a> {
    cb: &'a Codebase,
    names: &'a CtorNames,
    p: &'a PropInfo,
    harness: &'a Harness,
    prog: &'a mono::Program,
    enc: &'a encode::Encoded,
    query: Query,
}

impl Job<'_> {
    /// What the plain query's `reply`, given `budget`, says about the property.
    fn plain_outcome(
        &self,
        cfg: &ProveConfig,
        label: &str,
        reply: Reply,
        budget: Duration,
    ) -> Attempt {
        match reply.answer {
            Answer::Unsat => Attempt::Proved {
                method: "smt".into(),
                solver: label.to_string(),
                assumed: self.prog.assumed.clone(),
            },
            Answer::Sat => self.replay(cfg, &reply.values.unwrap_or_default()),
            Answer::Unknown(why) => Attempt::Unknown(why),
            Answer::Timeout => Attempt::Timeout(format!(
                "the solver ran out of time ({} ms)",
                budget.as_millis()
            )),
        }
    }

    /// Replays a `sat` model in the interpreter (spec §5.1): a real failure refutes the
    /// property; a pass means the encoding is wrong (A18).
    fn replay(&self, cfg: &ProveConfig, values: &[Sexp]) -> Attempt {
        let params = &self.prog.params;
        if values.len() != params.len() {
            return Attempt::Unknown(format!(
                "internal: cannot decode the solver's model: {} values for {} inputs",
                values.len(),
                params.len()
            ));
        }
        let args = match params
            .iter()
            .zip(values)
            .map(|(t, v)| {
                decode::decode(self.prog, self.enc, t, v).and_then(|s| self.names.to_val(&s))
            })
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
        // Replay is mandatory (spec §5.1), so it is deliberately not capped by the call's
        // deadline: only by the trial's own limits.
        let trial = self
            .harness
            .run(&args, Instant::now() + self.harness.trial_timeout());
        match trial {
            // A checker bug, not a verdict on the property: never a refutation.
            Trial::Fail(Some(f)) if f.split(':').next() == Some("internal") => Attempt::Unknown(
                format!("internal: the solver's counterexample did not run: {f}"),
            ),
            Trial::Fail(_) => Attempt::Refuted { args, trial },
            Trial::Pass => Attempt::Mismatch(format!(
                "the solver's counterexample ({}) passes when run, so the SMT encoding is wrong (an alang bug); proof abandoned{}",
                inputs_text(self.cb, self.p, &args),
                dump_suffix(cfg, &self.p.name, &self.query, values)
            )),
            Trial::Budget(_) => Attempt::Unknown(
                "the solver's counterexample ran out of budget when replayed".into(),
            ),
        }
    }
}

/// `p`'s inputs `args` as `name = value, …` (A18), or `no inputs`.
pub(crate) fn inputs_text(cb: &Codebase, p: &PropInfo, args: &[Val]) -> String {
    if args.is_empty() {
        return "no inputs".into();
    }
    param_names(cb, p, args.len())
        .iter()
        .zip(args)
        .map(|(n, v)| format!("{n} = {}", v.source()))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The end of a mismatch message (A18): where query `q` and its model `values` were saved,
/// when a dump directory is set (`cfg.dump`, else `ALANG_SMT_DUMP`), or how to save them.
pub(crate) fn dump_suffix(cfg: &ProveConfig, property: &str, q: &Query, values: &[Sexp]) -> String {
    let dir = cfg.dump.clone().or_else(|| {
        std::env::var_os(DUMP_ENV)
            .filter(|d| !d.is_empty())
            .map(PathBuf::from)
    });
    match dir {
        Some(dir) => match dump(&dir, property, q, values) {
            Ok(path) => format!("; SMT saved to {}", path.display()),
            Err(e) => format!("; the SMT could not be saved in {}: {e}", dir.display()),
        },
        None => "; set ALANG_SMT_DUMP=DIR to save it".into(),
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
/// `prop`'s `fn`, whose parameters are only the inputs: the subject is not one of them).
pub(crate) fn param_names(cb: &Codebase, p: &PropInfo, n: usize) -> Vec<String> {
    let named = cb
        .stored_source(p.kind, &p.name)
        .ok()
        .flatten()
        .and_then(|src| source_params(&src))
        .unwrap_or_default();
    with_fallback(&named, n)
}

/// `n` input names from `named`, with `input N` (1-based) for one missing or written `_`.
fn with_fallback(named: &[String], n: usize) -> Vec<String> {
    (0..n)
        .map(|i| match named.get(i) {
            Some(x) if x != "_" => x.clone(),
            _ => format!("input {}", i + 1),
        })
        .collect()
}

/// The parameters of the property function in one stored form, if it is a `fn`.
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

fn proof(status: ProofStatus, solver: Option<String>, reason: Option<String>) -> Proof {
    Proof {
        status,
        method: None,
        solver,
        assumptions: Vec::new(),
        reason,
    }
}

/// The least time `prove_one` gives a replay, a shrink trial, and shrinking as a whole, so a
/// loaded machine does not cut them short.
const SLACK: Duration = Duration::from_secs(60);

/// Proves the property or law `name` alone, without sampling it first: the harness is built
/// as `check` builds it, and a refutation is shrunk, remembered and recorded as `check`
/// records a failure, so `cached` shows it. For tests; A16 wires proving into `check`.
#[doc(hidden)]
pub fn prove_one(cb: &mut Codebase, name: &str, cfg: ProveConfig) -> Proof {
    alang_smt::on_stack(move || {
        prove_here(cb, name, cfg).unwrap_or_else(|d| {
            proof(
                ProofStatus::Unknown,
                None,
                Some(format!("{}: {}", d.code, d.message)),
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
    let implementation = match runnable(&p, &cb.implementation(&p)?) {
        Ok(m) => m,
        Err(r) => {
            return not_attempted(
                r.fault
                    .unwrap_or_else(|| format!("it is {}", r.status.as_str())),
            );
        }
    };
    let cx = cb.eval_context()?;
    let names = CtorNames::new(&cx);
    let slack = cfg.time.max(SLACK);
    let mut check = CheckConfig::default();
    check.trial.timeout = check.trial.timeout.max(slack);
    let Some(tys) = param_types(cb, &cx, &p)? else {
        return not_attempted("its types are out of date; see `todo`".into());
    };
    let extra = extra_data(&cx, &tys);
    let harness = match Harness::new(cb, &cx, p.member, implementation, &extra, &check.trial) {
        Ok(h) => h,
        // As in `run_prop`: a property that does not lower fails (A16: not attempted).
        Err(ds) => {
            let fault = ds.first().map(|d| format!("{}: {}", d.code, d.message));
            let r = result(&p, Status::Failed, fault, 0, 0);
            if recordable(&r) {
                cb.record_check(&to_record(&p, implementation, &r))?;
            }
            return not_attempted("it fails when run".into());
        }
    };
    let mut prover = Prover::new(cfg.clone());
    let deadline = Instant::now() + cfg.time;
    let a = prover.attempt(cb, &names, &p, implementation, &harness, deadline);
    let label = prover.running_label().map(str::to_string);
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
            let until = Instant::now() + slack;
            let (small, last) = shrink_failure(&g, &tys, &harness, args, trial, &check, until);
            let (status, fault) = verdict(last);
            cb.remember_counterexample(p.member, &args_json(&small))?;
            // Seed 0, no trials and the default (sampled) evidence are placeholders: nothing
            // was sampled here. In `check`, a refutation carries sampling's (A16).
            let mut r = result(&p, status, fault, 0, 0);
            r.counterexample = Some(small.iter().map(Val::source).collect());
            if recordable(&r) {
                cb.record_check(&to_record(&p, implementation, &r))?;
            }
            Proof {
                method: Some("smt".into()),
                ..proof(ProofStatus::Refuted, label, None)
            }
        }
        Attempt::Mismatch(m) => proof(ProofStatus::Unknown, label, Some(m)),
        Attempt::Unknown(m) => proof(ProofStatus::Unknown, label, Some(m)),
        Attempt::Timeout(m) => proof(ProofStatus::Timeout, label, Some(m)),
        Attempt::NotAttempted(m) => proof(ProofStatus::NotAttempted, None, Some(m)),
        Attempt::NoSolver(m) => proof(ProofStatus::NoSolver, None, Some(m)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cvc5_shares_are_whole_buckets() {
        let ms = Duration::from_millis;
        assert_eq!(share(Flavour::Z3, ms(437)), ms(437));
        assert_eq!(share(Flavour::Cvc5, ms(437)), ms(400));
        assert_eq!(share(Flavour::Cvc5, ms(40)), ms(100));
        assert_eq!(share(Flavour::Cvc5, Duration::ZERO), ms(100));
        assert_eq!(share(Flavour::Cvc5, ms(500)), ms(500));
    }

    #[test]
    fn the_time_setting_is_a_positive_integer_of_milliseconds() {
        assert_eq!(time_from(None), DEFAULT_TIME);
        assert_eq!(time_from(Some("500")), Duration::from_millis(500));
        assert_eq!(time_from(Some(" 7 ")), Duration::from_millis(7));
        for bad in ["0", "-5", "", "2s", "1.5"] {
            assert_eq!(time_from(Some(bad)), DEFAULT_TIME, "{bad}");
        }
    }

    #[test]
    fn input_names_come_from_the_fn_with_fallbacks() {
        let ps = source_params("(law l (fn (a _ c) true))").unwrap();
        assert_eq!(ps, ["a", "_", "c"]);
        assert_eq!(with_fallback(&ps, 3), ["a", "input 2", "c"]);
        let ps = source_params("(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))").unwrap();
        assert_eq!(ps, ["x"]);
        // An example has no `fn`, so no names (and no inputs to name).
        assert_eq!(source_params("(law ex true)"), None);
        assert!(with_fallback(&[], 0).is_empty());
        // Unparseable or too short: `input N`.
        assert_eq!(source_params("(law"), None);
        assert_eq!(with_fallback(&[], 2), ["input 1", "input 2"]);
    }

    /// A case whose query's script is `answer`, so a fake solver can read its answer off it.
    fn case(ctor: &str, answer: &str) -> query::Case {
        query::Case {
            ctor: ctor.into(),
            base: false,
            query: Query {
                script: answer.into(),
                values: Vec::new(),
            },
        }
    }

    /// Answers a query from its script, recording each one.
    fn fake(asked: &mut Vec<String>) -> impl FnMut(&Query, Duration) -> Answer + '_ {
        |q, _| {
            asked.push(q.script.clone());
            assert!(q.values.is_empty(), "an induction case asks for no model");
            match q.script.as_str() {
                "unsat" => Answer::Unsat,
                "sat" => Answer::Sat,
                "timeout" => Answer::Timeout,
                _ => Answer::Unknown("incomplete".into()),
            }
        }
    }

    const PLENTY: Duration = Duration::from_secs(10);

    #[test]
    fn every_case_unsat_proves_by_induction_on_that_input() {
        let mut asked = Vec::new();
        let tries = vec![
            (
                "xs".to_string(),
                vec![case("Nil", "unsat"), case("Cons", "sat")],
            ),
            (
                "ys".to_string(),
                vec![case("Nil", "unsat"), case("Cons", "unsat")],
            ),
        ];
        let r = induct(tries, fake(&mut asked), || PLENTY, true, "plain".into());
        assert_eq!(r.unwrap(), "induction on ys");
        assert_eq!(asked, ["unsat", "sat", "unsat", "unsat"]);
    }

    #[test]
    fn an_induction_sat_is_unknown_never_a_refutation() {
        let mut asked = Vec::new();
        let tries = vec![(
            "xs".to_string(),
            vec![
                case("Nil", "unsat"),
                case("Cons", "sat"),
                case("More", "unsat"),
            ],
        )];
        let r = induct(tries, fake(&mut asked), || PLENTY, false, "plain".into());
        match r {
            Err(Attempt::Unknown(why)) => assert_eq!(why, "induction on xs: case Cons: sat"),
            other => panic!("{other:?}"),
        }
        // The candidate is abandoned at its first undecided case.
        assert_eq!(asked, ["unsat", "sat"]);
    }

    #[test]
    fn the_last_reason_wins_and_a_timeout_needs_a_spent_budget() {
        let mut asked = Vec::new();
        let tries = vec![
            ("a".to_string(), vec![case("Leaf", "timeout")]),
            (
                "b".to_string(),
                vec![case("Leaf", "unsat"), case("Node", "unknown")],
            ),
        ];
        // Time is left: unknown, with the last reason, though a query timed out.
        let r = induct(
            tries.clone(),
            fake(&mut asked),
            || PLENTY,
            false,
            "plain".into(),
        );
        match r {
            Err(Attempt::Unknown(why)) => assert_eq!(why, "induction on b: case Node: unknown"),
            other => panic!("{other:?}"),
        }
        // No time left: a timeout, and no query is sent once nothing remains.
        asked.clear();
        let r = induct(
            tries,
            fake(&mut asked),
            || Duration::ZERO,
            false,
            "plain".into(),
        );
        match r {
            Err(Attempt::Timeout(why)) => assert_eq!(why, "induction on a: case Leaf: timeout"),
            other => panic!("{other:?}"),
        }
        assert!(asked.is_empty(), "{asked:?}");
        // The plain query's timeout counts, and its reason stands when nothing is tried.
        let r = induct(
            Vec::new(),
            fake(&mut asked),
            || Duration::ZERO,
            true,
            "plain".into(),
        );
        match r {
            Err(Attempt::Timeout(why)) => assert_eq!(why, "plain"),
            other => panic!("{other:?}"),
        }
        // A candidate without cases proves nothing.
        let r = induct(
            vec![("a".to_string(), Vec::new())],
            fake(&mut asked),
            || PLENTY,
            false,
            "plain".into(),
        );
        assert!(matches!(r, Err(Attempt::Unknown(_))), "{r:?}");
    }
}

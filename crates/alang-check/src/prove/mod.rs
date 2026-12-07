//! Proving properties with an SMT solver (V5): the plain query, structural induction when it is
//! undecided (A19), the mandatory replay of every plain `sat` model in the interpreter, and the
//! mismatch report when the two disagree. V6: a property is first proved modularly, against its
//! callees' proved props instead of their bodies (`interfaces.rs`), then as V5 inlines them.
//!
//! mono, the encoder, model decoding and deep [`Val`]s recurse, so everything here runs on a
//! thread with an [`alang_smt::STACK`]-sized stack: `check` with `prove` (A1, and so
//! [`prove_one`]) spawns one with [`alang_smt::on_stack`] and runs the whole call there,
//! codebase, harness and solver included. A [`Codebase`] is `Send` but not `Sync`, so the
//! solver-side work cannot be sent alone to a worker thread while the caller keeps the
//! codebase.

pub(crate) mod combine;
mod induct;
mod interfaces;
mod names;
mod report;

use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use alang_interp::Halt;
use alang_smt::decode::SVal;
use alang_smt::{
    Answer, Flavour, Query, Reply, Sexp, Solver, SolverSpec, Stop, decode, encode, mono, query,
};
use alang_store::{Codebase, Hash, MemberRef, PropInfo};
use alang_syntax::Diagnostic;

use crate::harness::{Harness, Trial};
use crate::proofcache::Cache;
use crate::run::{CheckConfig, Scope, Unlowered, harness_for, runnable};
use crate::smtval::CtorNames;
use crate::val::Val;

use induct::{AfterPlain, Induction, after_plain, induct};
pub(crate) use interfaces::{Interfaces, Memo, Pair, requires_named, requires_of};
pub(crate) use names::param_names;
use report::dump_suffix;
pub(crate) use report::inputs_text;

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
    /// Why it was not proved (not_attempted/unknown/timeout/no_solver/vacuous), or the
    /// mismatch; for a proved proof, a note (V5.1 R8: the requires guard was not decided).
    pub reason: Option<String>,
    /// The callees whose proved props it used instead of their bodies (V6 A8), sorted and
    /// deduplicated: empty unless the proof is modular.
    pub callees: Vec<String>,
}

impl Proof {
    /// Whether the call's halt cut this attempt short: a `timeout` with reason `cancelled`,
    /// never cached.
    pub fn is_cancelled(&self) -> bool {
        self.status == ProofStatus::Timeout && self.reason.as_deref() == Some(CANCELLED)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofStatus {
    Proved,
    Refuted,
    Unknown,
    Timeout,
    NotAttempted,
    NoSolver,
    /// V5.1 R8: its requires rows can never hold all at once, so it proves nothing. Never
    /// cached.
    Vacuous,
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
            ProofStatus::Vacuous => "vacuous",
        }
    }
}

/// The per-property budget's environment override, in milliseconds (A17).
const TIME_ENV: &str = "ALANG_SMT_TIME_MS";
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
    /// The most a modular attempt gets (V6 A7): [`MODULAR_CAP`]. Raised only by tests, so a
    /// loaded machine does not turn a proof into a fallback.
    #[doc(hidden)]
    pub modular_cap: Duration,
    /// Treats R9's pinned query (V5.1) as `sat`, for the test that no proof is kept after a
    /// modular mismatch: a real pinned `sat` makes the inlined query `sat` too.
    #[doc(hidden)]
    pub force_pinned_sat: bool,
    /// Treats R8's guard query (V5.1) as undecided, for the test that a proof with a note is
    /// not cached: a real undecided guard needs a guard too hard for z3.
    #[doc(hidden)]
    pub force_guard_undecided: bool,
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
            modular_cap: MODULAR_CAP,
            force_pinned_sat: false,
            force_guard_undecided: false,
        }
    }
}

/// One `check` call's solver, started the first time a property needs it.
pub(crate) struct Prover {
    cfg: ProveConfig,
    /// `None` until first needed; then the solver, or the no-solver reason (A20).
    solver: Option<Result<Solver, String>>,
    /// The call's halt (`CheckConfig::trial.halt`): an attempt stops at once when it is
    /// requested, its solver query included.
    halt: Option<Halt>,
    /// V5.1 R9: the last attempt's modular mismatch, which the inlined encoding confirmed.
    mismatch: Option<String>,
}

/// The reason of an attempt cut short by the call's halt: a `timeout` proof, never cached.
pub(crate) const CANCELLED: &str = "cancelled";

/// The reason of an attempt the call had no time left for (A17): a `timeout` proof, never cached.
pub(crate) const CALL_OUT_OF_TIME: &str = "out of time for this call";

/// What one attempt gave.
#[derive(Debug)]
pub(crate) enum Attempt {
    Proved {
        method: String,
        solver: String,
        assumed: Vec<(String, MemberRef)>,
        /// The plain query: what a mismatch report saves (A18).
        query: Query,
        /// The abstracted callees' names (V6 A8), sorted: empty unless the proof is modular.
        callees: Vec<String>,
        /// The axioms the modular query used, `(callee, prop)` (V5.1 item 4): empty unless the
        /// proof is modular.
        axioms: Vec<(MemberRef, MemberRef)>,
        /// V5.1 R8 (D4): why the requires guard could not be checked (undecided), if so. Shown
        /// as the proof's reason; never cached.
        note: Option<String>,
    },
    /// A replayed failing input, before shrinking, and its trial.
    Refuted {
        args: Vec<Val>,
        trial: Trial,
    },
    Mismatch(String),
    /// V5.1 R9: a modular model (decoded, and as alang source) that passes when run: the
    /// callees' proved props are too weak, or the encoding is wrong. [`Prover::attempt`] tells
    /// the two apart and falls back; it never returns this.
    TooWeak {
        svals: Vec<SVal>,
        inputs: Vec<String>,
    },
    Unknown(String),
    Timeout(String),
    NotAttempted(String),
    NoSolver(String),
    /// V5.1 R8: proved, but its requires guard never holds: never cached.
    Vacuous,
    /// Cut short by the call's halt: says nothing about the property.
    Cancelled,
}

/// A20's no-solver reason for `why`.
fn no_solver(why: &str) -> String {
    format!(
        "no SMT solver: {why}; install z3 (`mise install`, or `brew install z3`) or set ALANG_SMT to its path"
    )
}

/// Starts the solver `choice` names (A20); its queries stop once `halt` is requested.
fn start(choice: Option<&str>, halt: Option<&Halt>) -> Result<Solver, String> {
    let mut solver = match SolverSpec::resolve(choice) {
        Ok(None) => return Err("no SMT solver: ALANG_SMT=none".into()),
        Ok(Some(spec)) => Solver::start(&spec).map_err(|e| no_solver(&e))?,
        Err(why) => return Err(no_solver(&why)),
    };
    solver.set_stop(halt.map(|h| {
        let h = h.clone();
        Arc::new(move || h.is_requested()) as Stop
    }));
    Ok(solver)
}

/// The solver in `slot`, starting it (from `choice`, A20, stopped by `halt`) the first time.
fn solver_in<'s>(
    slot: &'s mut Option<Result<Solver, String>>,
    choice: Option<&str>,
    halt: Option<&Halt>,
) -> Result<&'s mut Solver, String> {
    match slot.get_or_insert_with(|| start(choice, halt)) {
        Ok(s) => Ok(s),
        Err(why) => Err(why.clone()),
    }
}

impl Prover {
    /// A new prover; no solver is started until one is needed. Counted for tests
    /// ([`provers_made`]).
    pub(crate) fn new(cfg: ProveConfig) -> Prover {
        PROVERS_MADE.fetch_add(1, Ordering::Relaxed);
        Prover {
            cfg,
            solver: None,
            halt: None,
            mismatch: None,
        }
    }

    /// The prover with `halt` stopping its attempts and solver queries.
    pub(crate) fn with_halt(mut self, halt: Option<Halt>) -> Prover {
        self.halt = halt;
        self
    }

    /// Whether the call's halt was requested.
    fn halted(&self) -> bool {
        self.halt.as_ref().is_some_and(Halt::is_requested)
    }

    /// The solver's label if it has been started; never starts it.
    pub(crate) fn running_label(&self) -> Option<&str> {
        match &self.solver {
            Some(Ok(s)) => Some(s.label()),
            _ => None,
        }
    }

    /// Whether this prover encodes `+` wrongly (A22): its proofs are never stored.
    pub(crate) fn sabotaged(&self) -> bool {
        self.cfg.sabotage
    }

    /// Whether a start of the solver was tried and found none (A20); never starts it. Not yet
    /// tried is not unavailable.
    pub(crate) fn unavailable(&self) -> bool {
        matches!(self.solver, Some(Err(_)))
    }

    /// The per-property budget (A17), which a precondition query (V6 A12) gets too.
    pub(crate) fn time(&self) -> Duration {
        self.cfg.time
    }

    /// The encoding options this prover's queries are built with (A22).
    pub(crate) fn options(&self) -> encode::Options {
        encode::Options {
            sabotage: self.cfg.sabotage,
        }
    }

    /// Asks `q` within `budget` (rounded as [`limit_for`] does), starting the solver the first
    /// time: the reply, or the no-solver reason (A20).
    pub(crate) fn ask(&mut self, q: &Query, budget: Duration) -> Result<Reply, String> {
        let solver = solver_in(
            &mut self.solver,
            self.cfg.solver.as_deref(),
            self.halt.as_ref(),
        )?;
        let limit = limit_for(solver.flavour(), budget);
        Ok(solver.query(q, limit))
    }

    /// V5.1 R9: the last [`Prover::attempt`]'s modular mismatch, if it found one: a model of
    /// the modular query that passes when run, at which the inlined encoding also calls the
    /// property false. The attempt's own outcome is the fallback's; a proof from it must not be
    /// kept, since the pinned `sat` contradicts it.
    pub(crate) fn take_mismatch(&mut self) -> Option<String> {
        self.mismatch.take()
    }

    /// [`dump_suffix`] under this prover's settings.
    pub(crate) fn dump_suffix(&self, name: &str, what: &str, q: &Query, values: &[Sexp]) -> String {
        dump_suffix(&self.cfg, name, what, q, values)
    }

    /// The solver's label, starting it if it has not been; `None` when there is no solver
    /// (A15: then a cached proof's label is not compared).
    pub(crate) fn label(&mut self) -> Option<String> {
        solver_in(
            &mut self.solver,
            self.cfg.solver.as_deref(),
            self.halt.as_ref(),
        )
        .ok()
        .map(|s| s.label().to_string())
    }

    /// The mismatch message (A18) for a proof of `p` that a concrete input, `inputs` (alang
    /// source), fails: `query` is the proof's plain query, saved as a dump says.
    /// A modular proof (V6: `callees` non-empty) names its callees, whose proofs are the likely
    /// culprit.
    pub(crate) fn contradiction(
        &self,
        cb: &Codebase,
        p: &PropInfo,
        inputs: &[String],
        query: &Query,
        callees: &[String],
    ) -> String {
        let why = culprit(callees);
        format!(
            "the solver proved it, but it is false when run at ({}), so {why}; proof abandoned{}",
            inputs_text(cb, p, inputs),
            dump_suffix(
                &self.cfg,
                &p.name,
                "the solver proved it, but a concrete input fails it",
                query,
                &[]
            )
        )
    }

    /// Tries to prove `p` (against `implementation`, for a spec): mono, then the definedness
    /// obligations, then the plain query, then induction on each candidate input, all within
    /// the per-property budget and the call's `deadline` (A17). `harness` replays a plain
    /// query's model as `check` runs `p`; `names` are the call's constructor names. Must run on
    /// an [`alang_smt::STACK`]-sized stack.
    ///
    /// A requested halt makes it [`Attempt::Cancelled`] at once: before it starts, between
    /// queries, and within one (the solver polls the halt while it waits).
    ///
    /// V6 A7: when some callee has a valid interface (A6), the modular program (those callees
    /// abstracted, their proved props as axioms) is attempted first, with half of the budget up
    /// to [`MODULAR_CAP`]. Its proof is `Proved` with `callees`; a refutation (a replayed real
    /// failure) and a halt stand; anything else (an interface too weak, so a model that passes
    /// when replayed, or not attempted, unknown, a timeout) falls back to V5's inlined attempt
    /// with what remains. `inline_only` skips the modular attempt: a re-proof of another
    /// solver's V5 proof (A15) must be V5's, so that it is stored again under this solver.
    /// `cache` is the call's: the callees' validity is decided with its memo.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn attempt(
        &mut self,
        cb: &Codebase,
        cache: &mut Cache,
        names: &CtorNames,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        harness: &Harness,
        deadline: Instant,
        inline_only: bool,
    ) -> Attempt {
        self.mismatch = None;
        if self.halted() {
            return Attempt::Cancelled;
        }
        // The whole property's deadline (A17): its budget, capped by the call's.
        let until = Instant::now()
            .checked_add(self.cfg.time)
            .map_or(deadline, |t| t.min(deadline));
        let mut spent = None;
        // The inlined program, when the modular attempt built it first (R9).
        let mut inline = None;
        if let Some(prog) = (!inline_only)
            .then(|| modular(cb, cache, p, implementation))
            .flatten()
        {
            let now = Instant::now();
            let share = (until.saturating_duration_since(now) / 2).min(self.cfg.modular_cap);
            match self.attempt_program(
                &ToProve {
                    cb,
                    names,
                    p,
                    harness,
                    prog: &prog,
                },
                now + share,
            ) {
                Attempt::Proved {
                    method,
                    solver,
                    assumed,
                    query,
                    note,
                    ..
                } => {
                    let a = Attempt::Proved {
                        method,
                        solver,
                        assumed,
                        query,
                        callees: prog.abstracted.iter().map(|(n, _)| n.clone()).collect(),
                        axioms: prog.axioms.iter().map(|a| (a.callee, a.prop)).collect(),
                        note,
                    };
                    // R8 decides the guard on the inlined program: the modular one's axioms
                    // are quantified, and z3 rarely answers `sat` under them. When mono
                    // declines the inlined program, the modular program decides the guard instead.
                    if prog.guard.is_none() {
                        return a;
                    }
                    return match inlined(cb, p, implementation) {
                        Ok(inl) => self.vacuity(&inl, a, until),
                        Err(_) => self.vacuity(&prog, a, until),
                    };
                }
                // `attempt_program` never gives `Vacuous` (`vacuity` does); it would stand.
                a @ (Attempt::Refuted { .. }
                | Attempt::Cancelled
                | Attempt::NoSolver(_)
                | Attempt::Vacuous) => {
                    return a;
                }
                // V5.1 R9: a model that passes when run. Too weak, unless the inlined encoding,
                // pinned to the model's inputs, also calls the property false there: then the
                // shared encoding is wrong, which is reported. Either way, inline instead.
                Attempt::TooWeak { svals, inputs } => {
                    let built = inlined(cb, p, implementation);
                    if let Ok(inl) = &built {
                        self.confirm(cb, p, inl, &svals, &inputs, until);
                    }
                    inline = Some(built);
                    spent = Some(now.elapsed());
                }
                // Undecided: inline instead.
                Attempt::Mismatch(_)
                | Attempt::NotAttempted(_)
                | Attempt::Unknown(_)
                | Attempt::Timeout(_) => spent = Some(now.elapsed()),
            }
        }
        let built = inline.unwrap_or_else(|| inlined(cb, p, implementation));
        let prog = match built {
            Ok(prog) => prog,
            Err(mono::NotAttempted(why)) => return Attempt::NotAttempted(why),
        };
        let a = self.attempt_program(
            &ToProve {
                cb,
                names,
                p,
                harness,
                prog: &prog,
            },
            until,
        );
        match (a, spent) {
            // Say where the time went; the call's own out-of-time reason stays as it is (A17).
            (Attempt::Timeout(why), Some(t)) if why != CALL_OUT_OF_TIME => Attempt::Timeout(
                format!("{why}, after {} ms on the modular attempt", t.as_millis()),
            ),
            (a, _) => self.vacuity(&prog, a, until),
        }
    }

    /// V5.1 R8: `a`, unless it is a proof whose requires guard never holds: then
    /// [`Attempt::Vacuous`]. `prog` is the property's *inlined* program (no quantified axioms,
    /// no abstracted helpers), whichever way `a` was proved. The guard's query gets what
    /// remains by `until`, between [`GUARD_MIN`] (a proof is not lost for lack of a last slice)
    /// and [`GUARD_CAP`]. An undecided guard leaves the proof as it is, with a note (D4), which
    /// keeps it out of the cache so the next attempt decides the guard again; a halt cancels it.
    ///
    /// The inlined path encodes its program again here; encoding is cheap next to a query.
    fn vacuity(&mut self, prog: &mono::Program, mut a: Attempt, until: Instant) -> Attempt {
        if prog.guard.is_none() || !matches!(a, Attempt::Proved { .. }) {
            return a;
        }
        let enc = encode::encode(prog, self.options());
        let Some(q) = query::guard(prog, &enc) else {
            return a;
        };
        let budget = until
            .saturating_duration_since(Instant::now())
            .min(GUARD_CAP)
            .max(GUARD_MIN);
        let reply = if self.cfg.force_guard_undecided {
            Ok(Reply {
                answer: Answer::Unknown("forced for a test".into()),
                values: None,
            })
        } else {
            self.ask(&q, budget)
        };
        let why = match reply {
            Ok(Reply { answer, .. }) => match answer {
                Answer::Unsat => return Attempt::Vacuous,
                Answer::Sat => return a,
                Answer::Cancelled => return Attempt::Cancelled,
                Answer::Unknown(why) => why,
                Answer::Timeout => {
                    format!("the solver ran out of time ({} ms)", budget.as_millis())
                }
            },
            Err(why) => why,
        };
        if let Attempt::Proved { note, .. } = &mut a {
            *note = Some(format!(
                "could not check that the requires can hold ({why})"
            ));
        }
        a
    }

    /// V5.1 R9 (D8): whether the inlined program `inline`'s encoding, pinned to a modular
    /// model's inputs `svals` (`inputs` as alang source), also calls `p` false there. That
    /// model passes when run, so a `sat` is a bug in the shared encoding: it is kept as the
    /// attempt's mismatch. Anything else (`unsat`, undecided, a value that does not fit) says
    /// the interface was too weak, as is normal, and nothing is reported. Gets a quarter of
    /// what remains by `until`, up to [`PINNED_CAP`].
    fn confirm(
        &mut self,
        cb: &Codebase,
        p: &PropInfo,
        inline: &mono::Program,
        svals: &[SVal],
        inputs: &[String],
        until: Instant,
    ) {
        if inline.params.len() != svals.len() {
            return;
        }
        let enc = encode::encode(inline, self.options());
        let mut printer = enc.printer(None);
        let Some(args) = inline
            .params
            .iter()
            .zip(svals)
            .map(|(t, v)| mono::literal(inline, t, v).map(|m| printer.expr(&m)))
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        let budget = (until.saturating_duration_since(Instant::now()) / 4).min(PINNED_CAP);
        if budget.is_zero() {
            return;
        }
        let q = query::pinned(&enc, &args);
        let sat = matches!(
            self.ask(&q, budget),
            Ok(Reply {
                answer: Answer::Sat,
                ..
            })
        );
        if !(sat || self.cfg.force_pinned_sat) {
            return;
        }
        self.mismatch = Some(format!(
            "the solver's counterexample from the modular attempt ({}) passes when run, and the inlined encoding also says it fails there, so the SMT encoding is wrong (an alang bug){}",
            inputs_text(cb, p, inputs),
            dump_suffix(
                &self.cfg,
                &p.name,
                "the inlined encoding fails where the interpreter passes",
                &q,
                &[]
            )
        ));
    }

    /// One monomorphised program's attempt (V5): the definedness obligations, the plain query,
    /// then induction on each candidate input, all by `until`.
    fn attempt_program(&mut self, job: &ToProve<'_>, until: Instant) -> Attempt {
        let ToProve {
            cb,
            names,
            p,
            harness,
            prog,
        } = *job;
        if self.halted() {
            return Attempt::Cancelled;
        }
        let Prover {
            cfg, solver, halt, ..
        } = self;
        let solver = match solver_in(solver, cfg.solver.as_deref(), halt.as_ref()) {
            Ok(s) => s,
            Err(why) => return Attempt::NoSolver(why),
        };
        let flavour = solver.flavour();
        let remaining = || until.saturating_duration_since(Instant::now());
        if remaining().is_zero() {
            return Attempt::Timeout(CALL_OUT_OF_TIME.into());
        }
        let enc = encode::encode(
            prog,
            encode::Options {
                sabotage: cfg.sabotage,
            },
        );
        // A1: a division site is admitted only once its definedness obligation is unsat:
        // `bvsdiv` by zero is defined in SMT, so a proof over it could hide a fault.
        let obligations = query::definedness(prog, &enc);
        // V5.1 item 3 (D3): the obligations above may assume an instance's own requires rows
        // only once every call of it is shown to meet them.
        let calls = query::call_obligations(prog, &enc);
        let n = obligations.len() + calls.len();
        let checks = obligations
            .iter()
            .map(|o| {
                let site = &prog.sites[o.site];
                (&o.query, format!("{} at {}", site.kind.reason(), site.path))
            })
            .chain(calls.iter().map(|c| {
                let call = &prog.calls[c.site];
                let (row, _) = &call.requires[c.row];
                (
                    &c.query,
                    format!("a call may break {}/{row} at {}", call.callee, call.path),
                )
            }));
        for (i, (q, what)) in checks.enumerate() {
            // A1 + A17: an equal share of what remains, everything after the obligations (the
            // plain query and induction) counting as one more.
            let share = limit_for(flavour, remaining() / (n - i + 1) as u32);
            let cause = match solver.query(q, share).answer {
                Answer::Unsat => continue,
                Answer::Sat => String::new(),
                Answer::Timeout => " (the solver ran out of time)".into(),
                Answer::Unknown(why) => format!(" (the solver could not decide: {why})"),
                Answer::Cancelled => return Attempt::Cancelled,
            };
            return Attempt::NotAttempted(format!("{what}{cause}"));
        }
        let job = Job {
            cb,
            names,
            p,
            harness,
            prog,
            enc: &enc,
            query: query::plain(&enc),
        };
        // The plain query gets all that remains, or, when there is an induction candidate, a
        // quarter of it up to PLAIN_CAP: a true recursive law usually needs induction, and the
        // plain query then just runs out its time. The candidates split the rest (`induct`).
        let candidates = query::candidates(prog, &enc);
        let budget = if candidates.is_empty() {
            remaining()
        } else {
            (remaining() / 4).min(PLAIN_CAP)
        };
        let budget = limit_for(flavour, budget);
        let reply = solver.query(&job.query, budget);
        let answer = reply.answer.clone();
        let outcome = job.plain_outcome(cfg, solver.label(), reply, budget);
        let (timed_out, last) = match after_plain(&answer, outcome, !candidates.is_empty()) {
            AfterPlain::Done(a) => return a,
            AfterPlain::Induct { timed_out, last } => (timed_out, last),
        };
        let inputs = param_names(cb, p, prog.params.len());
        // Each candidate's cases are built only when it is tried.
        let tries = candidates
            .into_iter()
            .map(|i| (inputs[i].clone(), query::induction(prog, &enc, i)));
        let run = |q: &Query, t: Duration| solver.query(q, limit_for(flavour, t)).answer;
        match induct(tries, run, remaining, timed_out, last) {
            Induction::Proved(method) => Attempt::Proved {
                method,
                solver: solver.label().to_string(),
                assumed: rests_on(prog),
                query: job.query.clone(),
                callees: Vec::new(),
                axioms: Vec::new(),
                note: None,
            },
            Induction::Unknown(why) => Attempt::Unknown(why),
            Induction::Timeout(why) => Attempt::Timeout(why),
            Induction::Cancelled => Attempt::Cancelled,
        }
    }
}

/// The key of a modular proof of the encoded program `enc` (V6 A9): the hash of its plain
/// query, which holds everything the proof rests on (datatypes, inlined functions, the
/// abstracted callees' signatures and axioms, the property), and so changes exactly when the
/// query could.
pub(crate) fn modular_key(enc: &encode::Encoded) -> Hash {
    modular_key_of(&query::plain(enc).script)
}

/// [`modular_key`] of a plain query's `script`.
pub(crate) fn modular_key_of(script: &str) -> Hash {
    let mut bytes = b"alang-modular\0".to_vec();
    bytes.extend_from_slice(&alang_smt::ENCODING_VERSION.to_le_bytes());
    bytes.extend_from_slice(script.as_bytes());
    Hash::of(&bytes)
}

/// Why a proof that a concrete input contradicts is wrong: the encoding, or for a modular
/// proof (`callees` non-empty) perhaps one of the callees' proofs it rests on.
pub(crate) fn culprit(callees: &[String]) -> String {
    if callees.is_empty() {
        "the SMT encoding is wrong (an alang bug)".to_string()
    } else {
        format!(
            "one of the proofs it rests on (props of {}) or the SMT encoding is wrong (an alang bug)",
            callees.join(", ")
        )
    }
}

/// The most a modular attempt gets (V6 A7, A17): half of the budget, up to this, so that a
/// too-weak interface (which z3 rarely answers `sat` for) leaves the inlined attempt its time.
pub const MODULAR_CAP: Duration = Duration::from_secs(4);

/// The most R9's pinned query gets (V5.1): it asks about one concrete input, so it is quick
/// unless something is badly wrong.
const PINNED_CAP: Duration = Duration::from_millis(500);

/// The least R8's guard query (V5.1) gets, even past the property's deadline: a proof should
/// not be lost (or carry a note) for lack of a last slice.
const GUARD_MIN: Duration = Duration::from_millis(200);

/// The most R8's guard query (V5.1) gets: on the inlined program a satisfiable guard is quick,
/// so a long wait would only delay the proof and end in a note.
const GUARD_CAP: Duration = Duration::from_millis(500);

/// The most the plain query gets when there is an induction candidate.
const PLAIN_CAP: Duration = Duration::from_millis(500);

/// cvc5's per-query limit is a command-line flag, so each new limit restarts it: its limits
/// are rounded down to this bucket.
const CVC5_BUCKET: Duration = Duration::from_millis(100);

/// The timeout a query given `budget` runs with on `flavour`: the budget itself for z3; for
/// cvc5, rounded down to a multiple of [`CVC5_BUCKET`], and at least one bucket, so with less
/// than a bucket left it can exceed what remains by up to one bucket.
fn limit_for(flavour: Flavour, budget: Duration) -> Duration {
    match flavour {
        Flavour::Z3 => budget,
        Flavour::Cvc5 => {
            let b = CVC5_BUCKET.as_millis();
            Duration::from_millis(((budget.as_millis() / b).max(1) * b) as u64)
        }
    }
}

/// A property's program to attempt, and what its models are replayed with.
struct ToProve<'a> {
    cb: &'a Codebase,
    names: &'a CtorNames,
    p: &'a PropInfo,
    harness: &'a Harness,
    prog: &'a mono::Program,
}

/// The inlined attempt's specs (V5.1 item 3): no interfaces, but callees' requires rows, so
/// that an instance's own rows are assumed in its obligations, with its calls checked.
struct Inline<'a>(&'a Codebase);

impl mono::Specs for Inline<'_> {
    fn interface(&mut self, _: MemberRef) -> Option<Vec<PropInfo>> {
        None
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        requires_of(self.0, callee)
    }
}

/// `p`'s inlined program (V5): every callee inlined, with [`Inline`]'s requires rows (V5.1
/// item 3). R8's guard check and R9's pinned check build it this way too, so that each of
/// them poses the very program the inlined attempt proves.
fn inlined(
    cb: &Codebase,
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<mono::Program, mono::NotAttempted> {
    mono::property_with(cb, p.member, &p.name, implementation, &mut Inline(cb))
}

/// `p`'s modular program (V6 A6): its callees with valid interfaces abstracted, or `None` when
/// none has one (then the attempt is V5's alone) or mono declines it. Its chain is `p` alone,
/// as when its cached proof's validity is decided (A9), so a proof of it has the key that
/// validity looks up.
fn modular(
    cb: &Codebase,
    cache: &mut Cache,
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Option<mono::Program> {
    let mut ifs = cache.interfaces(cb, vec![(p.member, implementation)]);
    mono::property_with(cb, p.member, &p.name, implementation, &mut ifs)
        .ok()
        .filter(|prog| !prog.abstracted.is_empty())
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
                assumed: rests_on(self.prog),
                query: self.query.clone(),
                callees: Vec::new(),
                axioms: Vec::new(),
                note: None,
            },
            Answer::Sat => self.replay(cfg, &reply.values.unwrap_or_default()),
            Answer::Unknown(why) => Attempt::Unknown(why),
            Answer::Timeout => Attempt::Timeout(format!(
                "the solver ran out of time ({} ms)",
                budget.as_millis()
            )),
            Answer::Cancelled => Attempt::Cancelled,
        }
    }

    /// The `i`th input of a decoded model, `s`, as the harness takes it: an opaque input's
    /// representation (V5.1 item 2) wrapped in its generate-via pseudo-constructor.
    fn input(&self, i: usize, s: &SVal) -> Result<Val, String> {
        let val = self.names.to_val(s)?;
        let Some(Some(v)) = self.prog.vias.get(i) else {
            return Ok(val);
        };
        let name = self.names.via(v.data).ok_or_else(|| {
            format!(
                "internal: no generate-via name for data {}#{}",
                v.data.0, v.data.1
            )
        })?;
        Ok(Val::Ctor {
            ty: v.data,
            name: name.to_string(),
            args: vec![val],
        })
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
        let decoded = params
            .iter()
            .zip(values)
            .map(|(t, v)| decode::decode(self.prog, self.enc, t, v))
            .collect::<Result<Vec<SVal>, String>>()
            .and_then(|svals| {
                let args = svals
                    .iter()
                    .enumerate()
                    .map(|(i, s)| self.input(i, s))
                    .collect::<Result<Vec<Val>, String>>()?;
                Ok((svals, args))
            });
        let (svals, args) = match decoded {
            Ok(d) => d,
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
            // The call's halt cut the replay short: it says nothing about the property.
            Trial::Budget(f) if f.split(':').next() == Some("eval.cancelled") => Attempt::Cancelled,
            // V6 A7: the abstracted callees' interfaces are too weak, or (V5.1 R9) the encoding
            // is wrong; `Prover::attempt` tells which, and falls back to inlining them.
            Trial::Pass if !self.prog.abstracted.is_empty() => Attempt::TooWeak {
                svals,
                inputs: args.iter().map(Val::source).collect(),
            },
            Trial::Pass => Attempt::Mismatch(format!(
                "the solver's counterexample ({}) passes when run, so the SMT encoding is wrong (an alang bug); proof abandoned{}",
                inputs_text(
                    self.cb,
                    self.p,
                    &args.iter().map(Val::source).collect::<Vec<_>>()
                ),
                dump_suffix(
                    cfg,
                    &self.p.name,
                    "the solver's counterexample passes when run",
                    &self.query,
                    values
                )
            )),
            Trial::Budget(_) => Attempt::Unknown(
                "the solver's counterexample ran out of budget when replayed".into(),
            ),
        }
    }
}

fn proof(status: ProofStatus, solver: Option<String>, reason: Option<String>) -> Proof {
    Proof {
        status,
        method: None,
        solver,
        assumptions: Vec::new(),
        reason,
        callees: Vec::new(),
    }
}

/// V5.1 item 3: the tag of an assumed requires row among a proof's assumptions, before the
/// callee member and its `CALLEE/ROW` (`requires HASH.IDX CALLEE/ROW`). No name has a space,
/// so no assume-total name starts with it.
pub(crate) const REQUIRES_TAG: &str = "requires ";

/// What a proof of `prog` rests on, as a proof row stores it: its assume-total members (A26),
/// then each requires row its obligations assumed, tagged [`REQUIRES_TAG`] (V5.1 item 3), so
/// that the proof holds only while each is still current ([`crate::proofcache`]).
fn rests_on(prog: &mono::Program) -> Vec<(String, MemberRef)> {
    let rows = prog.assumed_rows.iter().map(|(n, callee, rm)| {
        let at = format!("{}.{}", callee.hash, callee.idx);
        (format!("{REQUIRES_TAG}{at} {n}"), *rm)
    });
    prog.assumed.iter().cloned().chain(rows).collect()
}

/// The display names of assumptions `names` (A26): sorted, without duplicates, and without
/// the requires rows a proof assumed (V5.1 item 3), which are not assumptions a user made.
pub(crate) fn assumption_names<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let mut out: Vec<String> = names
        .into_iter()
        .filter(|n| !n.starts_with(REQUIRES_TAG))
        .map(str::to_string)
        .collect();
    out.sort();
    out.dedup();
    out
}

/// How many [`Prover`]s this process has made: a test hook, to check that a path never
/// starts a solver (a plain check makes no prover at all).
#[doc(hidden)]
pub fn provers_made() -> usize {
    PROVERS_MADE.load(Ordering::Relaxed)
}

static PROVERS_MADE: AtomicUsize = AtomicUsize::new(0);

/// The proof field an attempt `a` gives, the running solver's label being `label`.
pub(crate) fn proof_of(a: &Attempt, label: Option<&str>) -> Proof {
    let label = label.map(str::to_string);
    match a {
        Attempt::Proved {
            method,
            solver,
            assumed,
            callees,
            note,
            ..
        } => Proof {
            status: ProofStatus::Proved,
            method: Some(method.clone()),
            solver: Some(solver.clone()),
            assumptions: assumption_names(assumed.iter().map(|(n, _)| n.as_str())),
            reason: note.clone(),
            callees: callees.clone(),
        },
        Attempt::Vacuous => proof(
            ProofStatus::Vacuous,
            label,
            Some("requires never holds".into()),
        ),
        Attempt::Refuted { .. } => Proof {
            method: Some("smt".into()),
            ..proof(ProofStatus::Refuted, label, None)
        },
        Attempt::Mismatch(m) | Attempt::Unknown(m) => {
            proof(ProofStatus::Unknown, label, Some(m.clone()))
        }
        Attempt::TooWeak { .. } => proof(
            ProofStatus::Unknown,
            label,
            Some("a model of the callees' proved props passes when run: they are too weak".into()),
        ),
        Attempt::Timeout(m) => proof(ProofStatus::Timeout, label, Some(m.clone())),
        Attempt::Cancelled => proof(ProofStatus::Timeout, label, Some(CANCELLED.into())),
        Attempt::NotAttempted(m) => proof(ProofStatus::NotAttempted, None, Some(m.clone())),
        Attempt::NoSolver(m) => proof(ProofStatus::NoSolver, None, Some(m.clone())),
    }
}

/// How long `prove_one`'s call may run beyond the per-property budget: sampling, the replay of
/// a model, and shrinking a refutation, on a loaded machine.
const SLACK: Duration = Duration::from_secs(60);

/// Checks the property or law `name` alone with proving: `check` with `Scope::Named(name)` and
/// `prove: Some(cfg)`, so it is sampled first (or its cached record used), and recorded as
/// `check` records it. Returns the proof field of the result named `name` (a spec's other
/// properties are never selected, since `name` is the property's own name), or, for a result
/// without one, a `NotAttempted` proof with the reason. For tests.
///
/// Only the call's budget is raised, to `cfg.time` plus a minute; trials keep their default
/// limits, which a replay or a shrink trial of the tests' small properties is well within.
#[doc(hidden)]
pub fn prove_one(cb: &mut Codebase, name: &str, cfg: ProveConfig) -> Proof {
    let check = CheckConfig {
        time: cfg.time.saturating_add(SLACK),
        prove: Some(cfg),
        ..CheckConfig::default()
    };
    let rs = match crate::run::check(cb, &Scope::Named(name.to_string()), &check) {
        Ok(rs) => rs,
        Err(d) => {
            return proof(
                ProofStatus::Unknown,
                None,
                Some(format!("{}: {}", d.code, d.message)),
            );
        }
    };
    match rs.into_iter().find(|r| r.property == name) {
        Some(r) => r.proof.unwrap_or_else(|| {
            let why = r
                .fault
                .unwrap_or_else(|| format!("it is {}", r.status.as_str()));
            proof(ProofStatus::NotAttempted, None, Some(why))
        }),
        None => proof(
            ProofStatus::Unknown,
            None,
            Some(format!("`{name}` is not a property or a law")),
        ),
    }
}

/// Attempts the property or law `name` without sampling it, and records nothing: the
/// attempt's own verdict, for tests of what an attempt decides about a property that
/// sampling would fail first (one that divides by zero, say). A refutation is not shrunk.
#[doc(hidden)]
pub fn attempt_one(cb: &mut Codebase, name: &str, cfg: ProveConfig) -> Proof {
    alang_smt::on_stack(move || {
        attempt_here(cb, name, cfg).unwrap_or_else(|d| {
            proof(
                ProofStatus::Unknown,
                None,
                Some(format!("{}: {}", d.code, d.message)),
            )
        })
    })
}

fn attempt_here(cb: &Codebase, name: &str, cfg: ProveConfig) -> Result<Proof, Diagnostic> {
    let not_attempted = |why: &str| Ok(proof(ProofStatus::NotAttempted, None, Some(why.into())));
    let p = cb
        .props()?
        .into_iter()
        .find(|p| p.name == name)
        .ok_or_else(|| Diagnostic::new("store.not_found", format!("no property `{name}`")))?;
    let implementation = match runnable(&p, &cb.implementation(&p)?) {
        Ok(m) => m,
        Err(r) => {
            let why = r
                .fault
                .unwrap_or_else(|| format!("it is {}", r.status.as_str()));
            return not_attempted(&why);
        }
    };
    let cx = cb.eval_context()?;
    let deadline = Instant::now() + cfg.time;
    let trial = CheckConfig::default().trial;
    // Lowered as `check` lowers it, but with a minute for that, whatever the budget.
    let low = match harness_for(cb, &cx, &p, implementation, &trial, Instant::now() + SLACK)? {
        Ok(low) => low,
        Err(Unlowered::OutOfDate) => return not_attempted("its types are out of date; see `todo`"),
        Err(Unlowered::Failed(_)) => return not_attempted("it fails when run"),
    };
    let mut prover = Prover::new(cfg);
    let names = CtorNames::new(&cx);
    let mut cache = Cache::load(cb)?;
    let a = prover.attempt(
        cb,
        &mut cache,
        &names,
        &p,
        implementation,
        &low.harness,
        deadline,
        false,
    );
    Ok(proof_of(&a, prover.running_label()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cvc5_limits_are_whole_buckets() {
        let ms = Duration::from_millis;
        assert_eq!(limit_for(Flavour::Z3, ms(437)), ms(437));
        assert_eq!(limit_for(Flavour::Cvc5, ms(437)), ms(400));
        assert_eq!(limit_for(Flavour::Cvc5, ms(40)), ms(100));
        assert_eq!(limit_for(Flavour::Cvc5, Duration::ZERO), ms(100));
        assert_eq!(limit_for(Flavour::Cvc5, ms(500)), ms(500));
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
}

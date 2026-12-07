//! Structural induction (spec §5.2, A19): what follows the plain query, and the loop over the
//! candidates' cases.

use std::time::{Duration, Instant};

use alang_smt::{Answer, Query, query};

use super::Attempt;

/// A17: a property that is not proved is a timeout only when some query timed out and less
/// than this remains of its budget.
const TIMEOUT_MARGIN: Duration = Duration::from_millis(50);

/// What follows the plain query.
#[derive(Debug)]
pub(super) enum AfterPlain {
    /// The plain query's outcome stands.
    Done(Attempt),
    /// Induction runs, after a plain query that timed out (or not) with reason `last`.
    Induct { timed_out: bool, last: String },
}

/// Induction follows only when the solver's own `answer` was undecided (unknown or timeout) and
/// there are candidates. A plain `sat` keeps its `outcome` whatever the replay made of it: a
/// refutation, a mismatch, or an inconclusive replay (a model that can't be decoded, an
/// internal fault, a replay out of budget), which says nothing that induction could settle.
pub(super) fn after_plain(answer: &Answer, outcome: Attempt, candidates: bool) -> AfterPlain {
    let undecided = matches!(answer, Answer::Unknown(_) | Answer::Timeout);
    match outcome {
        Attempt::Unknown(last) | Attempt::Timeout(last) if undecided && candidates => {
            AfterPlain::Induct {
                timed_out: *answer == Answer::Timeout,
                last,
            }
        }
        done => AfterPlain::Done(done),
    }
}

/// How an induction ended.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Induction {
    /// `induction on NAME`.
    Proved(String),
    /// Not proved; the last reason.
    Unknown(String),
    /// Not proved, a query timed out, and the budget is spent; the last reason.
    Timeout(String),
    /// A query was cancelled (the call was halted): nothing more is tried.
    Cancelled,
}

/// Structural induction (spec §5.2, A19) after a plain query that the solver left undecided
/// (`timed_out` says whether it timed out, `last` is its reason). `tries` are the candidates in
/// order, each as its input's name and its cases; `run` answers a query within a timeout.
///
/// The time `remaining` is split fairly: each candidate gets what remains divided by the
/// candidates left, and its cases share that, each getting all of the candidate's time still
/// left; a case's queries (V5.1: the ground hypotheses, then the generalised ones) are tried in
/// order, each getting the case's time left divided by the queries left, and the first `unsat`
/// closes the case. A candidate whose every case is `unsat` proves the property. Otherwise its
/// first case that isn't moves on to the next candidate, with the reason
/// `induction on NAME: case LABEL: sat|unknown|timeout`. A `sat` is never a counterexample
/// (spec §5.2: the hypotheses may just be too weak), so no model is asked for and the result
/// is never a refutation. With no candidate proved it is a timeout when some query timed out
/// and less than [`TIMEOUT_MARGIN`] remains, else unknown, with the last reason (A17). A cancelled
/// query ends it at once.
pub(super) fn induct<T>(
    tries: T,
    mut run: impl FnMut(&Query, Duration) -> Answer,
    remaining: impl Fn() -> Duration,
    mut timed_out: bool,
    mut last: String,
) -> Induction
where
    T: IntoIterator<Item = (String, Vec<query::Case>)>,
    T::IntoIter: ExactSizeIterator,
{
    let tries = tries.into_iter();
    let n = tries.len();
    'candidates: for (k, (name, cases)) in tries.enumerate() {
        let slot = Instant::now() + remaining() / (n - k) as u32;
        // A candidate always has cases; none would prove nothing.
        let mut proved = !cases.is_empty();
        for case in cases {
            let mut answer = Answer::Timeout;
            let m = case.queries.len();
            for (j, q) in case.queries.iter().enumerate() {
                // The case's queries split its time: each gets what is left over those left.
                let budget = (slot.saturating_duration_since(Instant::now()) / (m - j) as u32)
                    .min(remaining());
                answer = if budget.is_zero() {
                    Answer::Timeout
                } else {
                    run(q, budget)
                };
                match answer {
                    Answer::Unsat | Answer::Cancelled => break,
                    Answer::Timeout => timed_out = true,
                    Answer::Sat | Answer::Unknown(_) => {}
                }
            }
            let what = match answer {
                Answer::Unsat => continue,
                Answer::Sat => "sat",
                Answer::Unknown(_) => "unknown",
                Answer::Timeout => "timeout",
                Answer::Cancelled => return Induction::Cancelled,
            };
            last = format!("induction on {name}: case {}: {what}", case.label);
            proved = false;
            if remaining().is_zero() {
                break 'candidates;
            }
            break;
        }
        if proved {
            return Induction::Proved(format!("induction on {name}"));
        }
    }
    if timed_out && remaining() < TIMEOUT_MARGIN {
        Induction::Timeout(last)
    } else {
        Induction::Unknown(last)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A case labelled `label` whose queries' scripts are `answers`, comma-separated, so a fake
    /// solver can read each answer off its query.
    fn case(label: &str, answers: &str) -> query::Case {
        query::Case {
            ctor: label.trim_matches(['(', ')']).into(),
            label: label.into(),
            base: false,
            queries: answers
                .split(',')
                .map(|a| Query {
                    script: a.into(),
                    values: Vec::new(),
                })
                .collect(),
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
                "cancelled" => Answer::Cancelled,
                _ => Answer::Unknown("incomplete".into()),
            }
        }
    }

    const PLENTY: Duration = Duration::from_secs(10);

    fn tries(spec: &[(&str, &[(&str, &str)])]) -> Vec<(String, Vec<query::Case>)> {
        spec.iter()
            .map(|(name, cases)| {
                let cases = cases.iter().map(|(l, a)| case(l, a)).collect();
                (name.to_string(), cases)
            })
            .collect()
    }

    #[test]
    fn every_case_unsat_proves_by_induction_on_that_input() {
        let mut asked = Vec::new();
        let t = tries(&[
            ("xs", &[("(Nil)", "unsat"), ("(Cons _ _)", "sat")]),
            ("ys", &[("(Nil)", "unsat"), ("(Cons _ _)", "unsat")]),
        ]);
        let r = induct(t, fake(&mut asked), || PLENTY, true, "plain".into());
        assert_eq!(r, Induction::Proved("induction on ys".into()));
        assert_eq!(asked, ["unsat", "sat", "unsat", "unsat"]);
    }

    #[test]
    fn a_cases_first_unsat_query_closes_it() {
        let mut asked = Vec::new();
        let t = tries(&[(
            "xs",
            &[
                ("(Nil)", "unsat"),
                ("(Cons _ _)", "unsat,never"),
                ("(Snoc _ _)", "sat,unsat"),
                ("(Two _ _)", "timeout,unsat"),
            ],
        )]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(r, Induction::Proved("induction on xs".into()));
        assert_eq!(
            asked,
            ["unsat", "unsat", "sat", "unsat", "timeout", "unsat"]
        );
        // A case is undecided when its last query is; a timeout on the way still counts.
        let mut asked = Vec::new();
        let t = tries(&[("xs", &[("(Cons _ _)", "timeout,sat")])]);
        let r = induct(
            t,
            fake(&mut asked),
            || Duration::ZERO,
            false,
            "plain".into(),
        );
        assert_eq!(asked, Vec::<String>::new());
        assert_eq!(
            r,
            Induction::Timeout("induction on xs: case (Cons _ _): timeout".into())
        );
        let mut asked = Vec::new();
        let t = tries(&[("xs", &[("(Cons _ _)", "timeout,sat")])]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(
            r,
            Induction::Unknown("induction on xs: case (Cons _ _): sat".into())
        );
        // An earlier query's timeout makes it a timeout once the budget is spent, with the last
        // query's reason.
        let left = std::cell::Cell::new(PLENTY);
        let mut asked = Vec::new();
        let mut answer = fake(&mut asked);
        let left = &left;
        let run = move |q: &Query, t: Duration| {
            let a = answer(q, t);
            if q.script == "unknown" {
                left.set(Duration::ZERO);
            }
            a
        };
        let t = tries(&[("xs", &[("(Cons _ _)", "timeout,unknown")])]);
        let r = induct(t, run, || left.get(), false, "plain".into());
        assert_eq!(
            r,
            Induction::Timeout("induction on xs: case (Cons _ _): unknown".into())
        );
        assert_eq!(asked, ["timeout", "unknown"]);
        // A cancelled query ends it at once, its case's other queries unasked.
        let mut asked = Vec::new();
        let t = tries(&[("xs", &[("(Cons _ _)", "cancelled,never")])]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(r, Induction::Cancelled);
        assert_eq!(asked, ["cancelled"]);
    }

    #[test]
    fn a_cases_queries_split_its_time() {
        let mut budgets = Vec::new();
        let t = tries(&[("xs", &[("(Cons _ _)", "sat,sat")])]);
        let run = |_: &Query, t: Duration| {
            budgets.push(t);
            Answer::Sat
        };
        induct(t, run, || PLENTY, false, "plain".into());
        // About half of the 10 s for the ground query; the rest, as it answered at once, for the
        // next.
        assert_eq!(budgets.len(), 2);
        let half = PLENTY / 2;
        assert!(
            budgets[0] <= half && budgets[0] + Duration::from_secs(2) >= half,
            "{budgets:?}"
        );
        assert!(budgets[1] > budgets[0], "{budgets:?}");
    }

    #[test]
    fn an_induction_sat_is_unknown_never_a_refutation() {
        let mut asked = Vec::new();
        let t = tries(&[(
            "e",
            &[
                ("(Lit _)", "unsat"),
                ("(If (BoolE _) _ _)", "sat"),
                ("(If (Same _ _) _ _)", "unsat"),
            ],
        )]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(
            r,
            Induction::Unknown("induction on e: case (If (BoolE _) _ _): sat".into())
        );
        // The candidate is abandoned at its first undecided case.
        assert_eq!(asked, ["unsat", "sat"]);
    }

    #[test]
    fn with_time_left_the_last_reason_is_unknown_though_a_query_timed_out() {
        let mut asked = Vec::new();
        let t = tries(&[
            ("a", &[("(Leaf)", "timeout")]),
            ("b", &[("(Leaf)", "unsat"), ("(Node _ _)", "unknown")]),
        ]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(
            r,
            Induction::Unknown("induction on b: case (Node _ _): unknown".into())
        );
    }

    #[test]
    fn with_no_time_left_a_timeout_sends_no_query() {
        let mut asked = Vec::new();
        let t = tries(&[("a", &[("(Leaf)", "unsat")]), ("b", &[("(Leaf)", "unsat")])]);
        let r = induct(
            t,
            fake(&mut asked),
            || Duration::ZERO,
            false,
            "plain".into(),
        );
        assert_eq!(
            r,
            Induction::Timeout("induction on a: case (Leaf): timeout".into())
        );
        assert!(asked.is_empty(), "{asked:?}");
    }

    #[test]
    fn the_plain_querys_timeout_counts_and_its_reason_stands_alone() {
        let mut asked = Vec::new();
        let r = induct(
            Vec::new(),
            fake(&mut asked),
            || Duration::ZERO,
            true,
            "plain".into(),
        );
        assert_eq!(r, Induction::Timeout("plain".into()));
    }

    #[test]
    fn a_cancelled_case_ends_the_induction_at_once() {
        let mut asked = Vec::new();
        let t = tries(&[
            ("a", &[("(Leaf)", "unsat"), ("(Node _ _)", "cancelled")]),
            ("b", &[("(Leaf)", "unsat")]),
        ]);
        let r = induct(t, fake(&mut asked), || PLENTY, true, "plain".into());
        assert_eq!(r, Induction::Cancelled);
        assert_eq!(asked, ["unsat", "cancelled"]);
    }

    #[test]
    fn a_candidate_without_cases_proves_nothing() {
        let mut asked = Vec::new();
        let t = tries(&[("a", &[])]);
        let r = induct(t, fake(&mut asked), || PLENTY, false, "plain".into());
        assert_eq!(r, Induction::Unknown("plain".into()));
    }

    #[test]
    fn each_candidate_gets_a_fair_share_of_what_remains() {
        let mut budgets = Vec::new();
        let t = tries(&[
            ("a", &[("(Leaf)", "sat")]),
            ("b", &[("(Leaf)", "sat")]),
            ("c", &[("(Leaf)", "sat")]),
            ("d", &[("(Leaf)", "sat")]),
        ]);
        let run = |_: &Query, t: Duration| {
            budgets.push(t);
            Answer::Sat
        };
        induct(t, run, || PLENTY, false, "plain".into());
        // With a constant 10 s left: 10/4, 10/3, 10/2, 10/1 (less the time the loop takes).
        let want = [2500, 3333, 5000, 10000];
        for (got, want) in budgets.iter().zip(want) {
            let got = got.as_millis();
            assert!(got <= want && got + 500 >= want, "{budgets:?}");
        }
        assert_eq!(budgets.len(), 4);
    }

    #[test]
    fn induction_follows_only_an_undecided_solver_answer() {
        let induct_after = |answer: Answer, outcome: Attempt, candidates: bool| {
            matches!(
                after_plain(&answer, outcome, candidates),
                AfterPlain::Induct { .. }
            )
        };
        // A sat whose replay was inconclusive keeps that outcome, unchanged.
        let undecoded = "internal: cannot decode the solver's model: oops";
        match after_plain(&Answer::Sat, Attempt::Unknown(undecoded.into()), true) {
            AfterPlain::Done(Attempt::Unknown(why)) => assert_eq!(why, undecoded),
            other => panic!("{other:?}"),
        }
        let out_of_budget = "the solver's counterexample ran out of budget when replayed";
        assert!(!induct_after(
            Answer::Sat,
            Attempt::Unknown(out_of_budget.into()),
            true
        ));
        // Undecided answers induct when there are candidates, and keep their reason.
        match after_plain(&Answer::Timeout, Attempt::Timeout("slow".into()), true) {
            AfterPlain::Induct { timed_out, last } => {
                assert!(timed_out);
                assert_eq!(last, "slow");
            }
            other => panic!("{other:?}"),
        }
        assert!(induct_after(
            Answer::Unknown("incomplete".into()),
            Attempt::Unknown("incomplete".into()),
            true
        ));
        // Without candidates the plain outcome stands.
        assert!(!induct_after(
            Answer::Timeout,
            Attempt::Timeout("slow".into()),
            false
        ));
    }
}

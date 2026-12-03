//! V5.1 item 3 (D3), cross-checked: small generated caller/callee programs whose callee has
//! requires rows. Every property reported proved (fresh, or from the cache after the callee's
//! rows change) is run in the interpreter on boundary inputs, and must never fault or return
//! false there.
//!
//! Each case defines a callee `f` (dividing by its input, by its input minus a constant, or
//! guarded) with a row `main` and perhaps a row outside the fragment, two props (one guarded
//! by the rows, one not), and every caller law (calls at its input, behind a guard, at
//! constants). It proves `f`'s props or not, changes its rows (not at all, weakened,
//! strengthened, a row outside the fragment added), proves the props again or leaves them
//! cached, then proves each law, modularly when `f`'s props are valid and inlined otherwise.
//! Every body, row, extra row and change is covered, some in two modes (see [`cases`]); the
//! cases are split over a few tests so that they run in parallel.
//!
//! Reverting any of the fixes for item 3's three soundness holes (an abstracted callee's
//! calls, stale assumed rows, an abstracted callee with a row outside the fragment) makes
//! this fail.

mod common;

use std::time::Duration;

use alang_check::ProofStatus;
use alang_check::prove::{ProveConfig, prove_one};
use alang_interp::EvalOutcome;
use alang_store::Codebase;
use common::{cb, cfg};

/// The callee's body over `n`; 3 is the templates' constant.
const BODIES: [&str; 3] = ["(/ 100 n)", "(/ 100 (- n 3))", "(if (eq n 0) 0 (/ 100 n))"];

/// The callee's unguarded prop: it calls `f` at an expression, not at its input, so its hash
/// leaves out the rows (V6 A3), and its cached proof outlives a change to them. Its argument
/// meets every row the templates use.
const COVER: &str = "(fn (n) (eq (f (if (> n 5) n 7)) (f (if (> n 5) n 7))))";

/// The callee's row, `main`.
const ROWS: [&str; 3] = ["(not (eq n 0))", "(> n 0)", "(not (eq n 3))"];

/// A row outside the fragment (String), always true.
const SHORT: &str = "(requires short (fn (n) (eq (string-length \"ab\") 2)))";

#[derive(Debug, Clone, Copy)]
enum Change {
    None,
    /// `main` becomes `true`.
    Weaken,
    /// A row `extra`, `(> n 5)`, is added.
    Strengthen,
    /// [`SHORT`] is added.
    AddShort,
}

const CHANGES: [Change; 4] = [
    Change::None,
    Change::Weaken,
    Change::Strengthen,
    Change::AddShort,
];

/// The caller laws' bodies over their input `x`, laws `l0`…: every case defines them all.
const CALLERS: [&str; 5] = [
    "(eq (f x) (f x))",
    "(eq (f 0) (f 0))",
    "(eq (f 3) (f 3))",
    "(if (> x 0) (eq (f x) (f x)) true)",
    "(if (eq x 3) true (eq (f x) (f x)))",
];

/// The boundary inputs every proved property runs on: 0, ±1, the templates' constant, and
/// the Int extremes.
const INPUTS: [&str; 6] = [
    "0",
    "1",
    "-1",
    "3",
    "4611686018427387903",
    "(- -4611686018427387903 1)",
];

#[derive(Debug, Clone, Copy)]
struct Case {
    body: usize,
    row: usize,
    short: bool,
    change: Change,
    /// The callee's prop is proved before the change.
    before: bool,
    /// The callee's prop is proved again after the change.
    fresh: bool,
}

impl Case {
    /// The callee's spec with `rows` (its requires forms).
    fn spec(rows: &[String]) -> String {
        format!(
            "(spec f : (-> Int Int)\n  {}\n  (prop same (fn (n) (eq (f n) (f n))))\n  (prop cover {COVER}))",
            rows.join("\n  ")
        )
    }

    fn rows_before(&self) -> Vec<String> {
        let mut rows = vec![format!("(requires main (fn (n) {}))", ROWS[self.row])];
        if self.short {
            rows.push(SHORT.into());
        }
        rows
    }

    fn rows_after(&self) -> Vec<String> {
        let mut rows = self.rows_before();
        match self.change {
            Change::None => {}
            Change::Weaken => rows[0] = "(requires main (fn (n) true))".into(),
            Change::Strengthen => rows.push("(requires extra (fn (n) (> n 5)))".into()),
            Change::AddShort if !self.short => rows.push(SHORT.into()),
            Change::AddShort => {}
        }
        rows
    }

    /// The source of each row's condition over `n`, for running the prop as its guard runs it.
    fn conditions(rows: &[String]) -> Vec<String> {
        rows.iter()
            .map(|r| {
                let start = r.find("(fn (n) ").expect("a row's function") + "(fn (n) ".len();
                r[start..r.len() - 2].to_string()
            })
            .collect()
    }
}

/// A small fixed-seed generator (an LCG), so that the sample is the same on every run.
struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

const SHARDS: usize = 8;

/// The sample: every body, row, extra row and change, once with the callee's proof made
/// before the change and left cached (the case the cache must get right); and, for about one
/// in three of them (a fixed-seed generator's choice), once more in a mode it picks among the
/// other three (proved before and again after, only after, never).
fn cases() -> Vec<Case> {
    let mut g = Lcg(0x5eed_d3d3);
    let mut out = Vec::new();
    for body in 0..BODIES.len() {
        for row in 0..ROWS.len() {
            for short in [false, true] {
                for change in CHANGES {
                    let case = Case {
                        body,
                        row,
                        short,
                        change,
                        before: true,
                        fresh: false,
                    };
                    out.push(case);
                    if g.below(3) == 0 {
                        let (before, fresh) =
                            [(true, true), (false, true), (false, false)][g.below(3)];
                        out.push(Case {
                            before,
                            fresh,
                            ..case
                        });
                    }
                }
            }
        }
    }
    out
}

fn quick() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(5),
        ..cfg()
    }
}

/// `((fn (v) BODY) INPUT)` evaluates to `true` without a fault.
fn holds(c: &Codebase, var: &str, body: &str, input: &str) -> Result<(), String> {
    let src = format!("((fn ({var}) {body}) {input})");
    match alang_interp::eval(c, &src, &Default::default()) {
        Ok(v) if v.outcome == EvalOutcome::Value("true".into()) => Ok(()),
        Ok(v) => Err(format!("{src} gives {:?}", v.outcome)),
        Err(ds) => Err(format!("{src} faults: {:?}", ds[0].code)),
    }
}

/// Runs `case` (on a [`alang_smt::STACK`]-sized stack: `cached` may decide a modular row's
/// validity), and returns what was proved and cross-checked, or the first disagreement.
fn run(case: &Case) -> Result<Vec<&'static str>, String> {
    let mut checked = Vec::new();
    let laws: Vec<String> = CALLERS
        .iter()
        .enumerate()
        .map(|(k, body)| format!("(law l{k} (fn (x) {body}))"))
        .collect();
    let mut c = cb(&format!(
        "(def f (fn (n) {}))\n{}\n{}",
        BODIES[case.body],
        Case::spec(&case.rows_before()),
        laws.join("\n")
    ));
    if case.before {
        prove_one(&mut c, "f/same", quick());
        prove_one(&mut c, "f/cover", quick());
    }
    let after = case.rows_after();
    if after != case.rows_before() {
        c.update("f", &Case::spec(&after))
            .map_err(|d| format!("update: {d:?}"))?;
    }
    if case.fresh {
        prove_one(&mut c, "f/same", quick());
        prove_one(&mut c, "f/cover", quick());
    }
    // The callee's prop, as the cache shows it now (fresh, or a row from before the change).
    let shown = alang_check::cached(&c, "f/same").map_err(|d| format!("cached: {d:?}"))?;
    if shown[0].proof.as_ref().map(|p| p.status) == Some(ProofStatus::Proved) {
        let body = Case::conditions(&after)
            .iter()
            .rev()
            .fold("(eq (f n) (f n))".to_string(), |b, c| {
                format!("(if {c} {b} true)")
            });
        for i in INPUTS {
            holds(&c, "n", &body, i).map_err(|e| format!("f/same proved, but {e}"))?;
        }
        checked.push("f/same");
    }
    let shown = alang_check::cached(&c, "f/cover").map_err(|d| format!("cached: {d:?}"))?;
    if shown[0].proof.as_ref().map(|p| p.status) == Some(ProofStatus::Proved) {
        for i in INPUTS {
            holds(&c, "n", &format!("({COVER} n)"), i)
                .map_err(|e| format!("f/cover proved, but {e}"))?;
        }
        checked.push("f/cover");
    }
    for (k, body) in CALLERS.iter().enumerate() {
        let l = prove_one(&mut c, &format!("l{k}"), quick());
        if l.status == ProofStatus::Proved {
            for i in INPUTS {
                holds(&c, "x", body, i)
                    .map_err(|e| format!("l{k} proved ({:?}), but {e}", l.callees))?;
            }
            checked.push(if l.callees.is_empty() {
                "inlined"
            } else {
                "modular"
            });
        }
    }
    Ok(checked)
}

fn shard(k: usize) {
    if alang_smt::test_solver().is_none() {
        return;
    }
    for (i, case) in cases().iter().enumerate().filter(|(i, _)| i % SHARDS == k) {
        let case = *case;
        match alang_smt::on_stack(move || run(&case)) {
            Ok(checked) => eprintln!("case {i} {case:?}: {checked:?}"),
            Err(e) => panic!("case {i} {case:?}: {e}"),
        }
    }
}

#[test]
fn requires_cross_check_0() {
    shard(0);
}

#[test]
fn requires_cross_check_1() {
    shard(1);
}

#[test]
fn requires_cross_check_2() {
    shard(2);
}

#[test]
fn requires_cross_check_3() {
    shard(3);
}

#[test]
fn requires_cross_check_4() {
    shard(4);
}

#[test]
fn requires_cross_check_5() {
    shard(5);
}

#[test]
fn requires_cross_check_6() {
    shard(6);
}

#[test]
fn requires_cross_check_7() {
    shard(7);
}

/// Every mode occurs in the sample.
#[test]
fn the_sample_covers_each_mode() {
    let cs = cases();
    let combos = BODIES.len() * ROWS.len() * 2 * CHANGES.len();
    assert!(cs.len() > combos && cs.len() < 2 * combos, "{}", cs.len());
    for (before, fresh) in [(true, false), (true, true), (false, true), (false, false)] {
        assert!(
            cs.iter().any(|c| c.before == before && c.fresh == fresh),
            "before {before} fresh {fresh}"
        );
    }
}

//! How strong a property's evidence is. Weakest first: `example` (no inputs; one run), `sampled`
//! (random trials), `exhaustive` (every input up to a size), `proved` (by an SMT solver, V5).

use crate::run::{CheckResult, Status};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Evidence {
    /// A property without inputs, run once.
    Example,
    /// Random trials.
    Sampled,
    /// Every input of size at most `bound` ran; `complete` when those are all the inputs there
    /// are. For a failure, `bound` is the counterexample's size.
    Exhaustive { bound: u32, complete: bool },
    /// Proved by an SMT solver (V5); the result's `proof` has the details.
    Proved,
}

impl Evidence {
    pub fn as_str(self) -> &'static str {
        match self {
            Evidence::Example => "example",
            Evidence::Sampled => "sampled",
            Evidence::Exhaustive { .. } => "exhaustive",
            Evidence::Proved => "proved",
        }
    }

    pub fn bound(self) -> Option<u32> {
        match self {
            Evidence::Exhaustive { bound, .. } => Some(bound),
            _ => None,
        }
    }

    pub fn complete(self) -> bool {
        matches!(self, Evidence::Exhaustive { complete: true, .. })
    }

    /// Evidence as a check record stores it; an unknown level reads as `sampled`.
    pub fn from_parts(level: &str, bound: Option<u32>, complete: bool) -> Evidence {
        match level {
            "example" => Evidence::Example,
            "exhaustive" => Evidence::Exhaustive {
                bound: bound.unwrap_or(0),
                complete,
            },
            "proved" => Evidence::Proved,
            _ => Evidence::Sampled,
        }
    }

    /// Orders evidence by strength: a pass replaces a cached pass only if it is at least as
    /// strong. A larger exhaustive bound is stronger, and a complete one strongest.
    pub fn strength(self) -> (u8, u32) {
        match self {
            Evidence::Example => (0, 0),
            Evidence::Sampled => (1, 0),
            Evidence::Exhaustive { complete: true, .. } => (2, u32::MAX),
            Evidence::Exhaustive { bound, .. } => (2, bound),
            Evidence::Proved => (3, 0),
        }
    }

    /// How a pass with this evidence reads after `passed`: `example`, `sampled, 100 trials`,
    /// `exhaustive ≤4` or `exhaustive, complete`.
    pub fn label(self, trials: u32) -> String {
        match self {
            Evidence::Example => "example".into(),
            Evidence::Sampled => {
                format!(
                    "sampled, {trials} {}",
                    if trials == 1 { "trial" } else { "trials" }
                )
            }
            Evidence::Exhaustive { complete: true, .. } => "exhaustive, complete".into(),
            Evidence::Exhaustive { bound, .. } => format!("exhaustive ≤{bound}"),
            Evidence::Proved => "proved".into(),
        }
    }
}

impl CheckResult {
    /// The status, with a pass's evidence: `passed (exhaustive ≤4)`, `failed`, `unchecked`, …
    /// A proved pass reads `passed (proved)`, `passed (proved by induction on xs)` or
    /// `passed (proved, assuming total: f, g)` (A13), or with `, modular via f` (V6 A8).
    pub fn status_text(&self) -> String {
        match (self.status, self.evidence) {
            (Status::Passed, Some(Evidence::Proved)) => format!("passed ({})", self.proved_text()),
            (Status::Passed, Some(e)) => format!("passed ({})", e.label(self.trials)),
            (s, _) => s.as_str().to_string(),
        }
    }

    /// `proved`, then ` by induction on xs` for an induction, then `, modular via f, g` for a
    /// modular proof (V6 A8), then `, assuming total: f, g`.
    fn proved_text(&self) -> String {
        let mut s = String::from("proved");
        let Some(p) = &self.proof else {
            return s;
        };
        if let Some(m) = p.method.as_deref().filter(|m| *m != "smt") {
            s.push_str(" by ");
            s.push_str(m);
        }
        if !p.callees.is_empty() {
            s.push_str(", modular via ");
            s.push_str(&p.callees.join(", "));
        }
        if !p.assumptions.is_empty() {
            s.push_str(", assuming total: ");
            s.push_str(&p.assumptions.join(", "));
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strength_orders_the_ladder() {
        let ladder = [
            Evidence::Example,
            Evidence::Sampled,
            Evidence::Exhaustive {
                bound: 0,
                complete: false,
            },
            Evidence::Exhaustive {
                bound: 5,
                complete: false,
            },
            Evidence::Exhaustive {
                bound: 2,
                complete: true,
            },
            Evidence::Proved,
        ];
        assert!(ladder.windows(2).all(|w| w[0].strength() < w[1].strength()));
    }

    #[test]
    fn evidence_round_trips_through_its_parts() {
        for e in [
            Evidence::Example,
            Evidence::Sampled,
            Evidence::Exhaustive {
                bound: 3,
                complete: false,
            },
            Evidence::Exhaustive {
                bound: 1,
                complete: true,
            },
            Evidence::Proved,
        ] {
            assert_eq!(Evidence::from_parts(e.as_str(), e.bound(), e.complete()), e);
        }
        assert_eq!(Evidence::from_parts("???", None, false), Evidence::Sampled);
    }

    #[test]
    fn labels() {
        assert_eq!(Evidence::Sampled.label(1), "sampled, 1 trial");
        assert_eq!(Evidence::Sampled.label(100), "sampled, 100 trials");
        assert_eq!(
            Evidence::Exhaustive {
                bound: 4,
                complete: false
            }
            .label(9),
            "exhaustive ≤4"
        );
        assert_eq!(
            Evidence::Exhaustive {
                bound: 4,
                complete: true
            }
            .label(9),
            "exhaustive, complete"
        );
        assert_eq!(Evidence::Example.label(1), "example");
    }

    #[test]
    fn proved_texts() {
        use crate::prove::{Proof, ProofStatus};
        let modular = |method: &str, callees: &[&str], assumptions: &[&str]| CheckResult {
            evidence: Some(Evidence::Proved),
            proof: Some(Proof {
                status: ProofStatus::Proved,
                method: Some(method.into()),
                solver: Some("z3 5.4.1".into()),
                assumptions: assumptions.iter().map(|s| s.to_string()).collect(),
                reason: None,
                callees: callees.iter().map(|s| s.to_string()).collect(),
            }),
            ..crate::run::result(&law(), Status::Passed, None, 0, 100)
        };
        let proved = |method: &str, assumptions: &[&str]| modular(method, &[], assumptions);
        assert_eq!(proved("smt", &[]).status_text(), "passed (proved)");
        assert_eq!(
            proved("induction on xs", &[]).status_text(),
            "passed (proved by induction on xs)"
        );
        assert_eq!(
            proved("smt", &["f", "g"]).status_text(),
            "passed (proved, assuming total: f, g)"
        );
        assert_eq!(
            proved("induction on xs", &["f"]).status_text(),
            "passed (proved by induction on xs, assuming total: f)"
        );
        assert_eq!(
            modular("smt", &["append", "length"], &[]).status_text(),
            "passed (proved, modular via append, length)"
        );
        assert_eq!(
            modular("induction on xs", &["append"], &["f"]).status_text(),
            "passed (proved by induction on xs, modular via append, assuming total: f)"
        );
        // Without details (never made by `check`), just `proved`.
        let bare = CheckResult {
            proof: None,
            ..proved("smt", &[])
        };
        assert_eq!(bare.status_text(), "passed (proved)");
    }

    fn law() -> alang_store::PropInfo {
        alang_store::PropInfo {
            name: "l".into(),
            kind: alang_store::Kind::Law,
            member: alang_store::MemberRef {
                hash: alang_store::Hash([0; 32]),
                idx: 0,
            },
            target: None,
        }
    }
}

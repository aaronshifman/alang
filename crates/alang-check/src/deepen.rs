//! Iterative deepening: running a property on every input of size 0, then 1, then 2, … until it
//! fails, its inputs run out, or time does.

use std::ops::ControlFlow;
use std::time::Instant;

use alang_types::Ty;

use crate::enumerate::{Enumerator, Inputs, Stop};
use crate::harness::Trial;
use crate::val::Val;

/// How a deepening run ended.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Deepened {
    /// Every input of size at most `bound` passed. `complete` when those are all the inputs
    /// there are (see [`Enumerator::covers`]). `too_big`: the size whose layer had too many
    /// inputs to build ([`Stop::TooBig`]), when that ended the run before its time did.
    Passed {
        bound: u32,
        complete: bool,
        trials: u32,
        too_big: Option<u32>,
    },
    /// The first input that did not pass, which is one of the smallest: its size is `bound`, and
    /// every smaller input passed.
    Failed {
        args: Vec<Val>,
        trial: Trial,
        bound: u32,
        trials: u32,
    },
    /// Not even the inputs of size 0 all ran: time ran out, or there were too many.
    NoBound,
    /// An input type has no values, and why.
    Ungeneratable(String),
}

/// Runs `run` on the inputs of types `tys`, layer by layer, until `deadline`. `run` returns
/// `None` when a trial was cut short by the deadline: it says nothing about the property.
/// `stop_after`: `Some(k)`: stop once every input of size ≤ k passed (not complete unless the
/// inputs ran out there too).
pub(crate) fn deepen(
    en: &Enumerator,
    tys: &[Ty],
    deadline: Instant,
    stop_after: Option<u32>,
    run: &mut dyn FnMut(&[Val]) -> Option<Trial>,
) -> Deepened {
    // The size past which no parameter has more values, if every one is finite.
    let last = tys
        .iter()
        .try_fold(0u32, |m, t| Some(m.max(en.last_size(t)?)));
    // Whether those values are all there are: not for floats or chars, of which only some are
    // enumerated. Past `last` nothing new comes either way, so deepening ends there.
    let covered = tys.iter().all(|t| en.covers(t));
    let mut inputs = Inputs::new(en, tys);
    let mut trials = 0u32;
    let mut bound = None;
    let mut too_big = None;
    for n in 0..=u32::MAX {
        if Instant::now() >= deadline {
            break;
        }
        let mut cut = false;
        let mut failed = None;
        let visited = inputs.next_layer(&mut |args| {
            if Instant::now() >= deadline {
                cut = true;
                return ControlFlow::Break(());
            }
            match run(args) {
                None => {
                    cut = true;
                    ControlFlow::Break(())
                }
                Some(t) => {
                    trials = trials.saturating_add(1);
                    if t == Trial::Pass {
                        ControlFlow::Continue(())
                    } else {
                        failed = Some((args.to_vec(), t));
                        ControlFlow::Break(())
                    }
                }
            }
        });
        match visited {
            Err(Stop::Ungeneratable(why)) => return Deepened::Ungeneratable(why),
            Err(Stop::TooBig) => {
                too_big = Some(n);
                break;
            }
            Ok(_) => {}
        }
        if let Some((args, trial)) = failed {
            return Deepened::Failed {
                args,
                trial,
                bound: n,
                trials,
            };
        }
        if cut {
            break;
        }
        bound = Some(n);
        if last.is_some_and(|l| n >= l) {
            return Deepened::Passed {
                bound: n,
                complete: covered,
                trials,
                too_big: None,
            };
        }
        if stop_after.is_some_and(|k| n >= k) {
            return Deepened::Passed {
                bound: n,
                complete: false,
                trials,
                too_big: None,
            };
        }
    }
    match bound {
        Some(bound) => Deepened::Passed {
            bound,
            complete: false,
            trials,
            too_big,
        },
        None => Deepened::NoBound,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enumerate::fixtures::{AnyData, DATA, env};
    use crate::generate::Gen;
    use alang_syntax::{INT_MAX, INT_MIN};
    use std::time::Duration;

    fn later() -> Instant {
        Instant::now() + Duration::from_secs(60)
    }

    fn run_on(tys: &[Ty], run: &mut dyn FnMut(&[Val]) -> Option<Trial>) -> Deepened {
        let e = env(DATA);
        let g = Gen::new(&e, &AnyData, tys);
        let en = Enumerator::new(&g);
        deepen(&en, tys, later(), None, run)
    }

    #[test]
    fn finite_inputs_close() {
        let r = run_on(&[Ty::bool(), Ty::bool()], &mut |_| Some(Trial::Pass));
        assert_eq!(
            r,
            Deepened::Passed {
                bound: 0,
                complete: true,
                trials: 4,
                too_big: None
            }
        );
        let r = run_on(&[Ty::app("Option", vec![Ty::bool()])], &mut |_| {
            Some(Trial::Pass)
        });
        assert_eq!(
            r,
            Deepened::Passed {
                bound: 1,
                complete: true,
                trials: 3,
                too_big: None
            }
        );
    }

    #[test]
    fn partially_enumerated_inputs_never_close() {
        // Only edge-case floats and a small alphabet of chars are enumerated: when they run
        // out, deepening ends, but not every value ran.
        for tys in [
            vec![Ty::float()],
            vec![Ty::char()],
            vec![Ty::app("Option", vec![Ty::char()])],
            vec![Ty::bool(), Ty::float()],
        ] {
            let started = Instant::now();
            match run_on(&tys, &mut |_| Some(Trial::Pass)) {
                Deepened::Passed {
                    complete: false, ..
                } => {}
                other => panic!("{tys:?}: {other:?}"),
            }
            assert!(
                started.elapsed() < Duration::from_secs(10),
                "{tys:?}: deepening ends when the values run out"
            );
        }
    }

    #[test]
    fn the_first_failure_is_a_smallest_one() {
        // Layer 0 is [0]; layer 1 is [1, -1, INT_MIN, INT_MAX]; layer 2 is [2, -2].
        let r = run_on(&[Ty::int()], &mut |a| {
            Some(match a[0] {
                Val::Int(n) if n == 2 || n == -2 || n == 7 => Trial::Fail(None),
                Val::Int(n) => {
                    assert!(n.abs() < 2 || n == INT_MIN || n == INT_MAX);
                    Trial::Pass
                }
                _ => panic!(),
            })
        });
        assert_eq!(
            r,
            Deepened::Failed {
                args: vec![Val::Int(2)],
                trial: Trial::Fail(None),
                bound: 2,
                trials: 6
            }
        );
    }

    #[test]
    fn a_budget_failure_stops_the_deepening() {
        let r = run_on(&[Ty::int()], &mut |_| {
            Some(Trial::Budget("eval.budget_exceeded: x".into()))
        });
        assert!(
            matches!(
                r,
                Deepened::Failed {
                    bound: 0,
                    trials: 1,
                    ..
                }
            ),
            "{r:?}"
        );
    }

    /// The bound reached when the time runs out after `k` trials (simulated, so the test does not
    /// depend on the clock).
    fn bound_after(k: u32) -> Option<u32> {
        let mut left = k;
        let r = run_on(&[Ty::int(), Ty::bool()], &mut |_| {
            if left == 0 {
                return None;
            }
            left -= 1;
            Some(Trial::Pass)
        });
        match r {
            Deepened::Passed {
                bound,
                complete: false,
                ..
            } => Some(bound),
            Deepened::NoBound => None,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn more_time_never_lowers_the_bound() {
        let bounds: Vec<Option<u32>> = [0, 1, 2, 3, 10, 40, 200].map(bound_after).to_vec();
        assert_eq!(bounds[0], None);
        assert!(bounds.windows(2).all(|w| w[0] <= w[1]), "{bounds:?}");
        assert!(bounds[6].unwrap() >= 10, "{bounds:?}");
    }

    #[test]
    fn a_past_deadline_gives_no_bound() {
        let e = env(DATA);
        let tys = [Ty::int()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let r = deepen(&en, &tys, Instant::now(), None, &mut |_| Some(Trial::Pass));
        assert_eq!(r, Deepened::NoBound);
    }

    #[test]
    fn too_many_inputs_end_the_deepening_unfinished() {
        let e = env(DATA);
        let tys = [Ty::app("List", vec![Ty::bool()])];
        let g = Gen::new(&e, &AnyData, &tys);
        // Room for the layers up to 2 (29 nodes) but not 3 (56 more), which is reported.
        let en = Enumerator::with_limit(&g, 50);
        let r = deepen(&en, &tys, later(), None, &mut |_| Some(Trial::Pass));
        assert_eq!(
            r,
            Deepened::Passed {
                bound: 2,
                complete: false,
                trials: 7,
                too_big: Some(3)
            }
        );
    }

    #[test]
    fn a_non_regular_type_stops_at_the_node_limit_unfinished() {
        // The scope closes only at size 15, far past what the node limit can build, so the
        // deepening ends bounded and never claims `complete`.
        let e = env("(data (Pair2 a b) (MkPair2 a b))\n(data (P a) (PL a) (PN (P (Pair2 a a))))");
        let tys = [Ty::app("P", vec![Ty::bool()])];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        match deepen(&en, &tys, later(), None, &mut |_| Some(Trial::Pass)) {
            Deepened::Passed {
                bound,
                complete: false,
                ..
            } => assert!((7..15).contains(&bound), "{bound}"),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn deepening_stops_after_the_bound_it_was_given() {
        let e = env(DATA);
        let tys = [Ty::int()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let r = deepen(&en, &tys, later(), Some(2), &mut |_| Some(Trial::Pass));
        assert!(
            matches!(
                r,
                Deepened::Passed {
                    bound: 2,
                    complete: false,
                    too_big: None,
                    ..
                }
            ),
            "{r:?}"
        );
        // Finite inputs that run out first are still complete.
        let tys = [Ty::bool()];
        let g = Gen::new(&e, &AnyData, &tys);
        let en = Enumerator::new(&g);
        let r = deepen(&en, &tys, later(), Some(5), &mut |_| Some(Trial::Pass));
        assert!(
            matches!(r, Deepened::Passed { complete: true, .. }),
            "{r:?}"
        );
    }

    #[test]
    fn ungeneratable_inputs_are_reported() {
        let r = run_on(&[Ty::fun(Ty::int(), Ty::int())], &mut |_| Some(Trial::Pass));
        assert!(matches!(r, Deepened::Ungeneratable(_)), "{r:?}");
    }
}

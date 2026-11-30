//! Properties over the B1 builtin types.

use std::time::Duration;

use alang_check::{CheckConfig, CheckResult, Evidence, Scope, Status, check};
use alang_interp::Config;
use alang_store::Codebase;

/// The default config with generous deadlines, so that a slow machine never turns a verdict
/// into `Unchecked`.
fn generous() -> CheckConfig {
    let d = CheckConfig::default();
    CheckConfig {
        time: Duration::from_secs(60),
        trial: Config {
            timeout: Duration::from_secs(30),
            ..d.trial
        },
        ..d
    }
}

fn exhaustive(time: Duration) -> CheckConfig {
    CheckConfig {
        time,
        exhaustive: true,
        ..generous()
    }
}

fn run(c: &mut Codebase, scope: Scope) -> Vec<CheckResult> {
    check(c, &scope, &generous()).unwrap()
}

fn by<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter().find(|r| r.property == name).unwrap()
}

/// A law that fails on every non-empty byte string.
const EMPTY: &str = "(def empty? (fn (b) (eq (show b) \"#x\\\"\\\"\")))\n\
                     (law bytes-empty (fn (b) (empty? (the Bytes b))))";

#[test]
fn bytes_inputs_are_generated_shrunk_and_shown() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(law bytes-refl (fn (b) (eq (the Bytes b) b)))\n\
         (law bytes-same (fn (b) (eq (compare (the Bytes b) b) 0)))\n\
         (law bytes-hash (fn (b) (eq (hash (the Bytes b)) (hash b))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::All);
    assert_eq!(r.len(), 3);
    assert!(
        r.iter()
            .all(|x| x.status == Status::Passed && x.evidence == Some(Evidence::Sampled)),
        "{r:#?}"
    );
    // A law that fails on any non-empty input shrinks to the smallest one-byte counterexample.
    c.define(EMPTY).unwrap();
    let r = run(&mut c, Scope::Stale);
    let f = by(&r, "bytes-empty");
    assert_eq!(f.status, Status::Failed);
    assert_eq!(
        f.counterexample.as_ref().unwrap(),
        &vec!["#x\"00\"".to_string()]
    );
    assert!(f.trials > 0);
}

#[test]
fn a_remembered_bytes_counterexample_runs_first() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def blank? (fn (b) (eq (show b) \"#x\\\"\\\"\")))\n\
         (spec blank? : (-> Bytes Bool) (prop always (fn (b) (blank? b))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Stale);
    assert_eq!(r[0].counterexample, Some(vec!["#x\"00\"".to_string()]));
    // A different implementation, wrong only at `#x"00"`: caught by the remembered input
    // before any generated one, which needs it to round-trip through the JSON memory.
    c.update(
        "blank?",
        "(def blank? (fn (b) (not (eq (show b) \"#x\\\"00\\\"\"))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Stale);
    let f = by(&r, "blank?/always");
    assert_eq!((f.status, f.trials), (Status::Failed, 0), "{f:#?}");
    assert_eq!(f.counterexample, Some(vec!["#x\"00\"".to_string()]));
}

#[test]
fn bytes_inputs_enumerate_exhaustively() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law bytes-refl (fn (b) (eq (the Bytes b) b)))")
        .unwrap();
    let r = check(&mut c, &Scope::Stale, &exhaustive(Duration::from_secs(10))).unwrap();
    assert_eq!(r[0].status, Status::Passed, "{r:#?}");
    let Some(Evidence::Exhaustive {
        bound,
        complete: false,
    }) = r[0].evidence
    else {
        panic!("{:?}", r[0]);
    };
    assert!(bound >= 1, "{bound}");
    // The first enumerated failure is a smallest one.
    c.define(EMPTY).unwrap();
    let r = check(&mut c, &Scope::Stale, &exhaustive(Duration::from_secs(60))).unwrap();
    let f = by(&r, "bytes-empty");
    assert_eq!(f.status, Status::Failed);
    assert_eq!(
        f.counterexample.as_ref().unwrap(),
        &vec!["#x\"00\"".to_string()]
    );
    assert_eq!(
        f.evidence,
        Some(Evidence::Exhaustive {
            bound: 1,
            complete: false
        })
    );
}

/// `sqrt-square` bounds |x| on both sides: above 1e150 `x*x` overflows, and below about 1e-154
/// it underflows to 0, so the law would be false there.
#[test]
fn float_properties_hold() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(law floor-ceil (fn (x) (if (is-finite x) (if (<=. (floor x) x) (<=. x (ceil x)) false) true)))\n\
         (def fabs (fn (x) (if (<. x 0.0) (-. 0.0 x) x)))\n\
         (law sqrt-square (fn (x) (if (if (is-finite x) (if (<. (fabs x) 1.0e150) (<. 1.0e-150 (fabs x)) false) false)\n\
            (<=. (fabs (-. (sqrt (*. x x)) (fabs x))) (*. 1.0e-12 (fabs x))) true)))",
    )
    .unwrap();
    let r = run(&mut c, Scope::All);
    assert_eq!(r.len(), 2);
    assert!(r.iter().all(|x| x.status == Status::Passed), "{r:#?}");
}

/// A NaN counterexample prints as `#nan`, which reads back as the failing input.
#[test]
fn a_nan_counterexample_pastes_back() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law reflexive (fn (x) (<=. x x)))").unwrap();
    // NaN is 1 in 100 sampled Floats (N5a A1, S5-5), so 100 trials can miss it: run 1000.
    let cfg = CheckConfig {
        trials: 1000,
        ..generous()
    };
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(r[0].status, Status::Failed, "{r:#?}");
    let ce = &r[0].counterexample.as_ref().unwrap()[0];
    assert_eq!(ce, "#nan");
    let v = alang_interp::eval(&c, &format!("(<=. {ce} {ce})"), &Config::default()).unwrap();
    assert_eq!(v.outcome, alang_interp::EvalOutcome::Value("false".into()));
}

/// `shift-round-trip` keeps |x| < 10^6 < 2^20 and 0 <= k < 20 (the remainder before the absolute
/// value, so a sampled INT_MIN can't wrap), so `x << k` stays below 2^40 and shifting back
/// recovers x.
#[test]
fn bitwise_properties_hold() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(law xor-self (fn (x) (eq (bit-xor x x) 0)))\n\
         (law not-not (fn (x) (eq (bit-not (bit-not x)) x)))\n\
         (law not-is-minus (fn (x) (eq (bit-not x) (- -1 x))))\n\
         (law de-morgan-and (fn (x y) (eq (bit-not (bit-and x y)) (bit-or (bit-not x) (bit-not y)))))\n\
         (law de-morgan-or (fn (x y) (eq (bit-not (bit-or x y)) (bit-and (bit-not x) (bit-not y)))))\n\
         (law shift-round-trip (fn (x k) (let ((r (% k 20))) (let ((k (if (< r 0) (- 0 r) r)) (x (% x 1000000)))\n\
            (eq (shift-right k (shift-left k x)) x)))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::All);
    assert_eq!(r.len(), 6);
    assert!(r.iter().all(|x| x.status == Status::Passed), "{r:#?}");
}

/// `slice-length` folds i and j into 0..=n (the remainder before the absolute value, so a sampled
/// INT_MIN can't wrap). `compare-like-arrays` builds its arrays inside the property, so its `st`
/// touches no generated input.
#[test]
fn bytes_properties_hold() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(law utf8-round-trip (fn (s) (eq (bytes->string (string->bytes s)) (Some s))))\n\
         (law append-adds-lengths (fn (a b) (eq (bytes-length (bytes-append a b)) (+ (bytes-length a) (bytes-length b)))))\n\
         (law slice-has-its-width (fn (b i j) (let ((n (+ (bytes-length b) 1))) (let ((i (% i n)) (j (% j n)))\n\
            (let ((i (if (< i 0) (- 0 i) i)) (j (if (< j 0) (- 0 j) j)))\n\
            (if (<= i j) (eq (bytes-length (bytes-slice i j b)) (- j i)) true))))))\n\
         (law compare-like-arrays (fn (a b) (eq (compare a b) (compare (bytes-to-array a) (bytes-to-array b)))))\n\
         (law array-round-trip (fn (b) (eq (bytes-from-array (bytes-to-array b)) b)))",
    )
    .unwrap();
    let r = run(&mut c, Scope::All);
    assert_eq!(r.len(), 5);
    assert!(
        r.iter().all(|x| x.status == Status::Passed && x.trials > 0),
        "{r:#?}"
    );
}

//! Per-builtin interpreter tests for B1. Floats are compared through `show` (shortest
//! round-trip) and `hash` (bits).

use alang_interp::{Config, EvalOutcome, eval};
use alang_store::Codebase;

fn value(src: &str) -> String {
    let c = Codebase::open_in_memory().unwrap();
    match eval(&c, src, &Config::default()).unwrap().outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

#[test]
fn float_functions() {
    for (src, want) in [
        ("(sqrt 2.0)", "1.4142135623730951"),
        ("(sqrt -1.0)", "#nan"),
        ("(floor -1.5)", "-2.0"),
        ("(ceil -1.5)", "-1.0"),
        ("(round 2.5)", "3.0"),
        ("(round -2.5)", "-3.0"),
        ("(round 0.49999999999999994)", "0.0"),
        ("(trunc -1.7)", "-1.0"),
        ("(exp 0.0)", "1.0"),
        ("(log 0.0)", "#-inf"),
        ("(log2 8.0)", "3.0"),
        ("(log10 1000.0)", "3.0"),
        ("(sin 0.0)", "0.0"),
        ("(cos 0.0)", "1.0"),
        ("(tan 0.0)", "0.0"),
        ("(asin 2.0)", "#nan"),
        ("(acos 1.0)", "0.0"),
        ("(atan #inf)", "1.5707963267948966"),
        ("(powf 2.0 10.0)", "1024.0"),
        ("(atan2 1.0 1.0)", "0.7853981633974483"),
        ("(/. 1.0 0.0)", "#inf"),
        ("(is-nan #nan)", "true"),
        ("(is-nan 1.0)", "false"),
        ("(is-infinite #-inf)", "true"),
        ("(is-finite #inf)", "false"),
        ("(is-finite -0.0)", "true"),
        ("(show #nan)", "\"#nan\""),
        ("(show (-. 0.0 #inf))", "\"#-inf\""),
    ] {
        assert_eq!(value(src), want, "{src}");
    }
}

#[test]
fn string_to_float() {
    for (s, want) in [
        ("3", "(Some 3.0)"),
        ("1e-3", "(Some 0.001)"),
        ("-0", "(Some -0.0)"),
        ("nan", "(Some #nan)"),
        ("inf", "(Some #inf)"),
        ("-inf", "(Some #-inf)"),
        ("1e999", "(Some #inf)"),
        ("", "(None)"),
        (" 1", "(None)"),
        ("+1", "(None)"),
        ("1.", "(None)"),
        ("NaN", "(None)"),
    ] {
        assert_eq!(value(&format!("(string->float \"{s}\")")), want, "{s:?}");
    }
}

/// A23: every NaN is one value to `eq`, `compare` and `hash`, ordered after `#inf`; every other
/// float still compares by bits, so `-0.0` and `0.0` stay distinct.
#[test]
fn every_nan_is_one_value() {
    for (src, want) in [
        ("(eq (/. 0.0 0.0) #nan)", "true"),
        ("(eq #nan #nan)", "true"),
        // A smoke test: subtraction passes the NaN through, so these are identical bits on arm64
        // and x86. Distinct signs and payloads are covered by structural.rs's unit tests.
        ("(compare (/. 0.0 0.0) (-. 0.0 (/. 0.0 0.0)))", "0"),
        ("(compare #nan #inf)", "1"),
        ("(compare #inf #nan)", "-1"),
        ("(compare #-inf #nan)", "-1"),
        ("(compare -0.0 0.0)", "-1"),
        ("(eq -0.0 0.0)", "false"),
        ("(eq (hash (/. 0.0 0.0)) (hash #nan))", "true"),
        (
            "(eq (hash (/. 0.0 0.0)) (hash (-. 0.0 (/. 0.0 0.0))))",
            "true",
        ),
        ("(eq (Some (/. 0.0 0.0)) (Some #nan))", "true"),
        ("(<=. #nan #nan)", "false"),
    ] {
        assert_eq!(value(src), want, "{src}");
    }
}

const INT_MAX: &str = "4611686018427387903";
const INT_MIN: &str = "-4611686018427387904";

/// The fault `src` raises: its code and message.
fn fault(src: &str) -> (String, String) {
    let c = Codebase::open_in_memory().unwrap();
    match eval(&c, src, &Config::default()) {
        Err(ds) => (ds[0].code.to_string(), ds[0].message.clone()),
        Ok(v) => panic!("{src}: {:?}", v.outcome),
    }
}

/// Bitwise operations on the 63-bit two's-complement value: `bit-count` counts all 63 bits,
/// `shift-left` wraps within them like `*`, `shift-right` is arithmetic and
/// `shift-right-logical` shifts the 63 bits in zeros.
#[test]
fn bitwise_ops() {
    let cases: Vec<(String, &str)> = vec![
        ("(bit-and 12 10)".into(), "8"),
        ("(bit-or 12 10)".into(), "14"),
        ("(bit-xor 12 10)".into(), "6"),
        ("(bit-not 0)".into(), "-1"),
        (format!("(bit-not {INT_MAX})"), INT_MIN),
        ("(bit-count -1)".into(), "63"),
        ("(bit-count 0)".into(), "0"),
        ("(bit-count 12345)".into(), "6"),
        (format!("(bit-count {INT_MIN})"), "1"),
        ("(shift-left 1 62)".into(), INT_MIN),
        ("(shift-left 3 62)".into(), INT_MIN),
        ("(shift-left -1 62)".into(), INT_MIN),
        ("(shift-left 5 0)".into(), "5"),
        ("(shift-right -8 1)".into(), "-4"),
        ("(shift-right -1 62)".into(), "-1"),
        (format!("(shift-right {INT_MAX} 61)"), "1"),
        ("(shift-right-logical -1 1)".into(), INT_MAX),
        ("(shift-right-logical -1 0)".into(), "-1"),
        ("(shift-right-logical -1 62)".into(), "1"),
        (format!("(bit-and {INT_MIN} -1)"), INT_MIN),
    ];
    for (src, want) in cases {
        assert_eq!(value(&src), want, "{src}");
    }
}

/// A shift amount outside 0..=62 faults with `int.bad_shift`; the message names the amount and
/// the range.
#[test]
fn a_bad_shift_amount_faults() {
    for k in ["63", "-1", INT_MAX, INT_MIN] {
        for f in ["shift-left", "shift-right", "shift-right-logical"] {
            let (code, msg) = fault(&format!("({f} 1 {k})"));
            assert_eq!(code, "int.bad_shift", "{f} {k}");
            assert_eq!(
                msg,
                format!("shift amount {k} is outside 0..=62"),
                "{f} {k}"
            );
        }
    }
}

/// Four seeds read from OS entropy are not all equal (a chance of 2^-189 that they are).
#[test]
fn random_seed_returns_varied_ints() {
    let v = value(
        "(let ((a (random-seed)) (b (random-seed)) (c (random-seed)) (d (random-seed)))\n\
         (if (eq a b) (if (eq b c) (eq c d) false) false))",
    );
    assert_eq!(v, "false");
}

#[test]
fn bytes_literals() {
    for (src, want) in [
        ("#x\"00FF\"", "#x\"00ff\""),
        ("#x\"\"", "#x\"\""),
        ("(show #x\"00FF\")", "\"#x\\\"00ff\\\"\""),
        ("(eq #x\"01\" #x\"01\")", "true"),
        ("(eq #x\"01\" #x\"0100\")", "false"),
        ("(compare #x\"01\" #x\"0100\")", "-1"),
        ("(compare #x\"ff\" #x\"0100\")", "1"),
        ("(compare #x\"\" #x\"00\")", "-1"),
        ("(compare #x\"7f\" #x\"80\")", "-1"),
        ("(match #x\"00\" (#x\"00\" 1) (_ 2))", "1"),
        ("(match #x\"0000\" (#x\"00\" 1) (_ 2))", "2"),
        ("(eq (hash #x\"61\") (hash \"a\"))", "false"),
        ("(eq (hash #x\"61\") (hash #x\"61\"))", "true"),
        ("(quote #x\"0A\")", "(quote #x\"0a\")"),
        (
            "(quote (fn (b) (match b (#x\"0a\" 1) (_ 2))))",
            "(quote (fn (v%1) (match v%1 (#x\"0a\" 1) (_ 2))))",
        ),
    ] {
        assert_eq!(value(src), want, "{src}");
    }
}

#[test]
fn a_spliced_bytes_literal_keeps_its_value() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def b (splice (quote #x\"0a\")))").unwrap();
    match eval(&c, "b", &Config::default()).unwrap().outcome {
        EvalOutcome::Value(v) => assert_eq!(v, "#x\"0a\""),
        o => panic!("{o:?}"),
    }
}

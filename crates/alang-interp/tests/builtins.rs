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
        ("(shift-left 62 1)".into(), INT_MIN),
        ("(shift-left 62 3)".into(), INT_MIN),
        ("(shift-left 62 -1)".into(), INT_MIN),
        ("(shift-left 0 5)".into(), "5"),
        ("(shift-right 1 -8)".into(), "-4"),
        ("(shift-right 62 -1)".into(), "-1"),
        (format!("(shift-right 61 {INT_MAX})"), "1"),
        ("(shift-right-logical 1 -1)".into(), INT_MAX),
        ("(shift-right-logical 0 -1)".into(), "-1"),
        ("(shift-right-logical 62 -1)".into(), "1"),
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
            let (code, msg) = fault(&format!("({f} {k} 1)"));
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

/// The Bytes builtins: indices are byte offsets, `bytes-slice` is start to end exclusive,
/// `bytes->string` is `None` on anything that isn't well-formed UTF-8 (a lone byte, a cut-off
/// sequence, a surrogate, past U+10FFFF).
#[test]
fn bytes_builtins() {
    for (src, want) in [
        (r#"(bytes-length #x"00ff10")"#, "3"),
        (r#"(bytes-length #x"")"#, "0"),
        (r#"(bytes-get #x"00ff10" 1)"#, "255"),
        (r#"(bytes-get #x"00ff10" 0)"#, "0"),
        (r#"(bytes-slice #x"00ff10" 1 3)"#, r#"#x"ff10""#),
        (r#"(bytes-slice #x"00ff10" 3 3)"#, r#"#x"""#),
        (r#"(bytes-slice #x"" 0 0)"#, r#"#x"""#),
        (r#"(bytes-append #x"00" #x"ff")"#, r#"#x"00ff""#),
        (r#"(bytes-append #x"" #x"")"#, r#"#x"""#),
        (r#"(string->bytes "é")"#, r#"#x"c3a9""#),
        (r#"(string->bytes "")"#, r#"#x"""#),
        (r#"(bytes->string #x"c3a9")"#, r#"(Some "é")"#),
        (r#"(bytes->string #x"")"#, r#"(Some "")"#),
        (r#"(bytes->string #x"61")"#, r#"(Some "a")"#),
        (r#"(bytes->string #x"ff")"#, "(None)"),
        (r#"(bytes->string #x"c3")"#, "(None)"),
        (r#"(bytes->string #x"eda080")"#, "(None)"),
        (r#"(bytes->string #x"f4908080")"#, "(None)"),
        (r#"(bytes->string #x"c0af")"#, "(None)"),
        ("(bytes-from-array (array-new 2 7))", r#"#x"0707""#),
        ("(bytes-from-array (array-new 0 7))", r#"#x"""#),
        ("(bytes-from-array (array-new 1 255))", r#"#x"ff""#),
        (r#"(bytes-to-array #x"0aff")"#, "(array 10 255)"),
        (r#"(bytes-to-array #x"")"#, "(array)"),
    ] {
        assert_eq!(value(src), want, "{src}");
    }
    for (src, code, msg) in [
        (
            r#"(bytes-get #x"00" 1)"#,
            "eval.index_out_of_bounds",
            "index 1 is out of bounds for length 1",
        ),
        (
            r#"(bytes-get #x"00" -1)"#,
            "eval.index_out_of_bounds",
            "index -1 is out of bounds for length 1",
        ),
        (
            r#"(bytes-slice #x"0011" 2 1)"#,
            "eval.index_out_of_bounds",
            "2..1 is not a range of bytes of length 2",
        ),
        (
            r#"(bytes-slice #x"0011" 0 3)"#,
            "eval.index_out_of_bounds",
            "0..3 is not a range of bytes of length 2",
        ),
        (
            r#"(bytes-slice #x"0011" -1 1)"#,
            "eval.index_out_of_bounds",
            "-1..1 is not a range of bytes of length 2",
        ),
        (
            "(bytes-from-array (array-new 1 256))",
            "eval.bad_byte",
            "element 0 is 256, which is not a byte (0..=255)",
        ),
        (
            "(let ((a (array-new 3 0))) (let ((u (array-set! a 2 -1))) (bytes-from-array a)))",
            "eval.bad_byte",
            "element 2 is -1, which is not a byte (0..=255)",
        ),
    ] {
        let (c, m) = fault(src);
        assert_eq!(c, code, "{src}");
        assert!(m.starts_with(msg), "{src}: {m}");
    }
}

/// `bytes-append` and `bytes-from-array` refuse a result over `max_alloc` bytes, like
/// `string-append`; `bytes-to-array` one over `max_alloc` elements, like `array-new`.
#[test]
fn bytes_results_are_limited_like_strings_and_arrays() {
    let c = Codebase::open_in_memory().unwrap();
    let config = Config {
        max_alloc: 3,
        ..Config::default()
    };
    for (src, msg) in [
        (
            r#"(bytes-append #x"0011" #x"2233")"#,
            "a byte string of 4 is larger than the limit of 3",
        ),
        (
            r#"(bytes-to-array #x"00112233")"#,
            "an array of 4 is larger than the limit of 3",
        ),
    ] {
        let ds = eval(&c, src, &config).unwrap_err();
        assert_eq!(ds[0].code, "eval.out_of_memory", "{src}");
        assert!(ds[0].message.starts_with(msg), "{src}: {}", ds[0].message);
    }
    for src in [
        r#"(bytes-append #x"0011" #x"22")"#,
        r#"(bytes-to-array #x"001122")"#,
        "(bytes-from-array (array-new 3 1))",
    ] {
        assert!(eval(&c, src, &config).is_ok(), "{src}");
    }
}

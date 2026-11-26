//! The text `string->float` accepts (B1 spec §3): the reader's float syntax without its
//! finiteness check (so `1e999` is `inf`), an integer, an exponent without a fraction, or `nan`,
//! `inf`, `-inf`. The native runtime's `float_grammar` (added later) mirrors `is_float_text`
//! exactly.

fn digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `-?D+(\.D+)?([eE][+-]?D+)?`.
fn is_float_text(s: &str) -> bool {
    let s = s.strip_prefix('-').unwrap_or(s);
    let (mant, exp) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let mant_ok = match mant.split_once('.') {
        Some((w, f)) => digits(w) && digits(f),
        None => digits(mant),
    };
    let exp_ok = exp.is_none_or(|e| digits(e.strip_prefix(['+', '-']).unwrap_or(e)));
    mant_ok && exp_ok
}

/// The correctly rounded value of `s`, or `None` when `s` is not float text.
pub fn parse_float_text(s: &str) -> Option<f64> {
    match s {
        "nan" => Some(f64::NAN),
        "inf" => Some(f64::INFINITY),
        "-inf" => Some(f64::NEG_INFINITY),
        _ if is_float_text(s) => s.parse().ok(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_the_grammar() {
        let ok = [
            ("0", 0.0),
            ("3", 3.0),
            ("-3", -3.0),
            ("1.5", 1.5),
            ("1e-3", 1e-3),
            ("1E3", 1e3),
            ("2.5e+2", 250.0),
            ("007", 7.0),
            ("1e999", f64::INFINITY),
            ("-1e999", f64::NEG_INFINITY),
            ("inf", f64::INFINITY),
            ("-inf", f64::NEG_INFINITY),
            ("5e-324", 5e-324),
            ("1e-400", 0.0),
        ];
        for (s, x) in ok {
            assert_eq!(
                parse_float_text(s).map(f64::to_bits),
                Some(x.to_bits()),
                "{s}"
            );
        }
        assert_eq!(
            parse_float_text("-0").map(f64::to_bits),
            Some((-0.0f64).to_bits())
        );
        assert_eq!(
            parse_float_text("nan").map(f64::to_bits),
            Some(f64::NAN.to_bits())
        );
    }

    #[test]
    fn rejects_everything_else() {
        for s in [
            "", " 1", "1 ", "+1", "1.", ".5", "1e", "1e+", "NaN", "Inf", "infinity", "-nan",
            "+inf", "0x10", "1_0", "--1", "1.2.3", "e5", "-", "١",
        ] {
            assert_eq!(parse_float_text(s), None, "{s:?}");
        }
    }
}

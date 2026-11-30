//! The validity window of an X.509 certificate's DER (plan A3), read without a parser
//! dependency: Certificate → TBSCertificate → [0] version? serial sigAlg issuer Validity.

/// One DER TLV: (tag, contents, rest). Definite lengths of up to 4 bytes only.
fn tlv(b: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&t, r) = b.split_first()?;
    let (&l0, mut r) = r.split_first()?;
    let len = if l0 < 0x80 {
        l0 as usize
    } else {
        let k = (l0 & 0x7f) as usize;
        if k == 0 || k > 4 || r.len() < k {
            return None;
        }
        let n = r[..k].iter().fold(0usize, |n, &x| (n << 8) | x as usize);
        r = &r[k..];
        n
    };
    (r.len() >= len).then(|| (t, &r[..len], &r[len..]))
}

/// (notBefore, notAfter) in seconds since the Unix epoch, or None if `der` doesn't parse.
pub fn validity(der: &[u8]) -> Option<(i64, i64)> {
    let (0x30, cert, _) = tlv(der)? else {
        return None;
    };
    let (0x30, tbs, _) = tlv(cert)? else {
        return None;
    };
    let mut r = tbs;
    if let (0xA0, _, rest) = tlv(r)? {
        r = rest;
    }
    for want in [0x02u8, 0x30, 0x30] {
        let (t, _, rest) = tlv(r)?;
        if t != want {
            return None;
        }
        r = rest;
    }
    let (0x30, v, _) = tlv(r)? else {
        return None;
    };
    let (t1, a, rest) = tlv(v)?;
    let (t2, b, _) = tlv(rest)?;
    Some((time(t1, a)?, time(t2, b)?))
}

/// UTCTime (0x17, YYMMDDHHMMSSZ; YY < 50 is 20YY) or GeneralizedTime (0x18, YYYYMMDDHHMMSSZ).
fn time(tag: u8, s: &[u8]) -> Option<i64> {
    let s = std::str::from_utf8(s).ok()?.strip_suffix('Z')?;
    if !s.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let (y, rest): (i64, &str) = match tag {
        0x17 if s.len() == 12 => {
            let y: i64 = s[..2].parse().ok()?;
            (if y < 50 { 2000 + y } else { 1900 + y }, &s[2..])
        }
        0x18 if s.len() == 14 => (s[..4].parse().ok()?, &s[4..]),
        _ => return None,
    };
    let n = |i: usize| rest.get(i..i + 2)?.parse::<i64>().ok();
    Some(days_from_civil(y, n(0)?, n(2)?) * 86400 + n(4)? * 3600 + n(6)? * 60 + n(8)?)
}

/// Days since 1970-01-01 (Howard Hinnant's algorithm).
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn civil_days() {
        assert_eq!(days_from_civil(1970, 1, 1), 0);
        assert_eq!(days_from_civil(2000, 3, 1), 11017);
        assert_eq!(days_from_civil(1969, 12, 31), -1);
    }

    #[test]
    fn utc_and_generalized_times() {
        // 2026-11-28T12:34:56Z = 1795869296.
        assert_eq!(time(0x17, b"261128123456Z"), Some(1795869296));
        assert_eq!(time(0x18, b"20261128123456Z"), Some(1795869296));
        // YY >= 50 is 19YY.
        assert_eq!(time(0x17, b"700101000000Z"), Some(0));
        assert_eq!(time(0x17, b"261128123456"), None);
        assert_eq!(time(0x17, b"2611281234+6Z"), None);
        assert_eq!(time(0x04, b"261128123456Z"), None);
    }

    #[test]
    fn long_lengths() {
        let mut b = vec![0x04, 0x82, 0x01, 0x00];
        b.extend(std::iter::repeat_n(7u8, 256));
        let (t, c, r) = tlv(&b).unwrap();
        assert_eq!((t, c.len(), r.len()), (0x04, 256, 0));
        assert_eq!(tlv(&b[..100]), None);
        assert_eq!(tlv(&[0x04, 0x80]), None);
    }
}

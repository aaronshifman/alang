//! "Did you mean" suggestions.

use alang_syntax::last_segment;

/// The closest candidate by edit distance (a swap of two adjacent chars is one edit), if it is
/// at most 2, less than `name`'s length, and at most half of it.
/// A namespaced candidate is also compared by its last segment, so `aera` finds `geo.area`.
/// Ties go to the first candidate.
pub fn suggest<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let limit = name.chars().count().min(3);
    let mut best: Option<(usize, &'a str)> = None;
    for c in candidates {
        if c == name {
            continue;
        }
        let d = swap_distance(name, c).min(swap_distance(name, last_segment(c)));
        // Within `limit` edits, and keeping at least half of `name`: two edits of a
        // three-letter name leave one letter, which says nothing (`bad` is not `gcd`).
        if d < limit && 2 * d <= name.chars().count() && best.is_none_or(|(bd, _)| d < bd) {
            best = Some((d, c));
        }
    }
    best.map(|(_, c)| c)
}

/// The edit distance between `a` and `b`, in chars, with swapping two adjacent chars one edit
/// (the optimal string alignment distance): `gte` is one edit from `get`.
fn swap_distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    // d[i][j]: the distance between a[..i] and b[..j].
    let mut d = vec![vec![0usize; b.len() + 1]; a.len() + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in d[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut best = (d[i - 1][j] + 1)
                .min(d[i][j - 1] + 1)
                .min(d[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(d[i - 2][j - 2] + 1);
            }
            d[i][j] = best;
        }
    }
    d[a.len()][b.len()]
}

/// The Levenshtein distance between `a` and `b`, in chars.
pub fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut cur = vec![i + 1; b.len() + 1];
        for (j, cb) in b.iter().enumerate() {
            let cost = usize::from(ca != *cb);
            cur[j + 1] = (prev[j] + cost).min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        prev = cur;
    }
    prev[b.len()]
}

#[cfg(test)]
mod tests {
    use super::suggest;

    #[test]
    fn namespaced_candidates_match_by_last_segment() {
        let names = ["geometry.shapes.area", "geo.Circle", "args"];
        assert_eq!(suggest("aera", names), Some("geometry.shapes.area"));
        assert_eq!(suggest("Circel", names), Some("geo.Circle"));
        assert_eq!(
            suggest("args", names),
            Some("geometry.shapes.area"),
            "an exact match is not a suggestion"
        );
        assert_eq!(suggest("zzzz", names), None);
    }

    /// Two edits of a three-letter name keep one letter: `bad` is not a near miss of `gcd` or
    /// `map` (review R11), though a single edit still is.
    #[test]
    fn a_suggestion_keeps_most_of_the_name() {
        let names = ["lib.std.int.gcd", "lib.std.list.map"];
        assert_eq!(suggest("bad", names), None);
        assert_eq!(suggest("mop", names), Some("lib.std.list.map"));
        // A swap of two letters is one edit.
        assert_eq!(suggest("gdc", names), Some("lib.std.int.gcd"));
        assert_eq!(suggest("lenght", ["length"]), Some("length"));
    }
}

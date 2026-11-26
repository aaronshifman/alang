//! "Did you mean" suggestions.

use alang_syntax::last_segment;

/// The closest candidate by edit distance, if it is at most 2 and less than `name`'s length.
/// A namespaced candidate is also compared by its last segment, so `aera` finds `geo.area`.
/// Ties go to the first candidate.
pub fn suggest<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let limit = name.chars().count().min(3);
    let mut best: Option<(usize, &'a str)> = None;
    for c in candidates {
        if c == name {
            continue;
        }
        let d = edit_distance(name, c).min(edit_distance(name, last_segment(c)));
        if d < limit && best.is_none_or(|(bd, _)| d < bd) {
            best = Some((d, c));
        }
    }
    best.map(|(_, c)| c)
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
}

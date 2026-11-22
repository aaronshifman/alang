use alang_syntax::{Sexpr, read_all};
use proptest::prelude::*;

/// Symbols the reader accepts: no leading digit, and no `-` followed by a digit.
fn symbol() -> impl Strategy<Value = String> {
    "[a-zA-Z+*/<>=!?_-][a-zA-Z0-9+*/<>=!?_.-]{0,8}".prop_filter("looks numeric", |s| {
        !(s.starts_with('-') && s[1..].starts_with(|c: char| c.is_ascii_digit()))
    })
}

fn sexpr() -> impl Strategy<Value = Sexpr> {
    let leaf = prop_oneof![
        symbol().prop_map(Sexpr::Symbol),
        any::<i64>().prop_map(Sexpr::Int),
        any::<f64>()
            .prop_filter("finite", |x| x.is_finite())
            .prop_map(Sexpr::Float),
        any::<String>().prop_map(Sexpr::Str),
        any::<char>().prop_map(Sexpr::Char),
    ];
    leaf.prop_recursive(4, 64, 8, |inner| {
        prop::collection::vec(inner, 0..8).prop_map(Sexpr::List)
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn print_then_read_is_identity(e in sexpr()) {
        let printed = e.to_string();
        let back = read_all(&printed).unwrap();
        prop_assert_eq!(&back, &vec![e]);
        // Canonical text is a fixpoint: print(read(s)) == s.
        prop_assert_eq!(back[0].to_string(), printed);
    }
}

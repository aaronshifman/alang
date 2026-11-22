use alang_syntax::{Sexpr, is_valid_symbol, read_all};
use proptest::prelude::*;

/// Symbols drawn from the reader's actual rule, including Unicode and punctuation.
fn symbol() -> impl Strategy<Value = String> {
    let ch = prop_oneof![
        4 => prop::char::range('!', '~'),
        1 => Just('#'),
        1 => Just('\\'),
        1 => Just(':'),
        1 => Just('|'),
        1 => Just('λ'),
        2 => any::<char>(),
    ];
    prop::collection::vec(ch, 1..9)
        .prop_map(|cs| cs.into_iter().collect::<String>())
        .prop_filter("valid symbol", |s| is_valid_symbol(s))
}

fn sexpr() -> impl Strategy<Value = Sexpr> {
    let int = prop_oneof![
        Just(i64::MIN),
        Just(i64::MAX),
        Just(0),
        Just(-1),
        any::<i64>()
    ];
    let leaf = prop_oneof![
        symbol().prop_map(Sexpr::Symbol),
        int.prop_map(Sexpr::Int),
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

    #[test]
    fn program_print_then_read_is_identity(forms in prop::collection::vec(sexpr(), 0..5)) {
        let printed = forms.iter().map(|f| f.to_string()).collect::<Vec<_>>().join("\n");
        prop_assert_eq!(read_all(&printed).unwrap(), forms);
    }
}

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

/// Structural equality with floats compared by bits, so `#nan` equals itself.
fn same(a: &Sexpr, b: &Sexpr) -> bool {
    match (a, b) {
        (Sexpr::Float(x), Sexpr::Float(y)) => x.to_bits() == y.to_bits(),
        (Sexpr::List(x), Sexpr::List(y)) | (Sexpr::Bracket(x), Sexpr::Bracket(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
        }
        _ => a == b,
    }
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
        any::<f64>().prop_map(|x| Sexpr::Float(if x.is_nan() { f64::NAN } else { x })),
        any::<String>().prop_map(Sexpr::Str),
        any::<char>().prop_map(Sexpr::Char),
        prop::collection::vec(any::<u8>(), 0..8).prop_map(Sexpr::Bytes),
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
        prop_assert!(back.len() == 1 && same(&back[0], &e), "{:?} vs {:?}", back, e);
        // Canonical text is a fixpoint: print(read(s)) == s.
        prop_assert_eq!(back[0].to_string(), printed);
    }

    #[test]
    fn program_print_then_read_is_identity(forms in prop::collection::vec(sexpr(), 0..5)) {
        let printed = forms.iter().map(|f| f.to_string()).collect::<Vec<_>>().join("\n");
        let back = read_all(&printed).unwrap();
        prop_assert!(
            back.len() == forms.len() && back.iter().zip(&forms).all(|(p, q)| same(p, q)),
            "{:?} vs {:?}", back, forms
        );
    }
}

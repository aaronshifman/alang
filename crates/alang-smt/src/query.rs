//! Query construction: the plain query (the negated property over free inputs).

use std::fmt::Write as _;

use crate::encode::{Encoded, symbol};
use crate::solver::Query;

/// The input constants `|x0|…`, as the encoder names the property's parameters.
pub fn inputs(e: &Encoded) -> Vec<String> {
    (0..e.inputs.len())
        .map(|i| symbol(&format!("x{i}")))
        .collect()
}

/// Declares the inputs, asserts their validity and the negated property: `values` = inputs.
/// `unsat` proves the property; a `sat` model's values are a candidate counterexample.
pub fn plain(e: &Encoded) -> Query {
    let xs = inputs(e);
    let mut script = e.decls.clone();
    for (x, (sort, valid)) in xs.iter().zip(&e.inputs) {
        let _ = writeln!(script, "(declare-const {x} {sort})");
        if let Some(v) = valid {
            let _ = writeln!(script, "(assert ({v} {x}))");
        }
    }
    let call = if xs.is_empty() {
        e.entry.clone()
    } else {
        format!("({} {})", e.entry, xs.join(" "))
    };
    let _ = writeln!(script, "(assert (not {call}))");
    Query { script, values: xs }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode, mono};
    use alang_store::Codebase;

    /// The plain query of law `law` in `src`.
    fn plain_of(src: &'static str, law: &'static str) -> Query {
        crate::on_stack(move || {
            let mut c = Codebase::open_in_memory().unwrap();
            c.define(src).unwrap();
            let p = c
                .props()
                .unwrap()
                .into_iter()
                .find(|p| p.name == law)
                .unwrap();
            let prog = mono::property(&c, p.member, &p.name, None).unwrap();
            plain(&encode::encode(&prog, Default::default()))
        })
    }

    #[test]
    fn inputs_are_declared_valid_and_the_property_negated() {
        let q = plain_of("(law l (fn (n c) (eq (char->int c) n)))", "l");
        assert_eq!(q.values, ["|x0|", "|x1|"]);
        let tail: Vec<&str> = q.script.lines().rev().take(4).collect();
        assert_eq!(
            tail,
            [
                "(assert (not (|prop| |x0| |x1|)))",
                "(assert (|valid:Char| |x1|))",
                "(declare-const |x1| (_ BitVec 21))",
                "(declare-const |x0| (_ BitVec 63))",
            ]
        );
    }

    #[test]
    fn a_property_without_inputs_is_negated_as_a_constant() {
        let q = plain_of("(law l (eq 1 1))", "l");
        assert!(q.values.is_empty());
        assert!(
            q.script.ends_with("(assert (not |prop|))\n"),
            "{}",
            q.script
        );
    }
}

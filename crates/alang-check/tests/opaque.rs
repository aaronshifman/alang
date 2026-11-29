//! Opaque types, generate-via and canonical-via in checking (L1).

mod common;

use alang_check::ProofStatus;
use alang_check::prove::prove_one;
use alang_smt::mono;
use alang_store::Codebase;
use common::{cb, cfg};

/// `Bag` is opaque with both options; `Wr` only has canonical-via.
const TYPES: &str = "(def mk-bag (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via mk-bag) (canonical-via bag-items) (Bag (List Int)))
(def wr-n (fn (w) (match w ((Wr n) n))))
(data Wr (canonical-via wr-n) (Wr Int))
(def same (fn (x y) (eq x y)))";

const LAWS: &str = "(law in-bag (fn (b) (>= (length (bag-items b)) 0)))
(law in-bags (fn (bs) (match bs ((Nil) true) ((Cons b _) (>= (length (bag-items b)) 0)))))
(law eq-bags (fn (xs) (eq (mk-bag xs) (mk-bag xs))))
(law size-only (fn (xs) (eq (length (bag-items (mk-bag xs))) (length xs))))
(law wr-only (fn (n) (eq (wr-n (Wr n)) n)))
(law cmp-wr (fn (n) (eq (compare (Wr n) (Wr n)) 0)))
(law hash-wr (fn (n) (eq (hash (Wr n)) (hash (Wr n)))))
(law show-wr (fn (n) (eq (show (Wr n)) (show (Wr n)))))
(law eq-wrs (fn (n) (eq (Cons (Wr n) (Nil)) (Cons (Wr n) (Nil)))))
(law same-wr (fn (n) (same (Wr n) (Wr n))))";

fn codebase() -> Codebase {
    let mut c = cb(TYPES);
    c.define(LAWS).unwrap_or_else(|d| panic!("{d:?}"));
    c
}

/// Why the prover does not attempt law `name`, or None if it does.
fn declined(c: &mut Codebase, name: &str) -> Option<String> {
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap();
    alang_smt::on_stack(move || mono::property(&*c, p.member, &p.name, None).err()).map(|n| n.0)
}

/// A4: an opaque input, or a structural builtin at a type that reaches canonical-via, is not
/// attempted; mentioning such a type otherwise is.
#[test]
fn opaque_inputs_and_canonical_eq_are_not_attempted() {
    let mut c = codebase();
    let mut why = |n: &str| declined(&mut c, n).unwrap_or_else(|| panic!("{n} is attempted"));
    assert_eq!(why("in-bag"), "uses opaque type Bag");
    // Through a container: the opaque type is named, not the container.
    assert_eq!(why("in-bags"), "uses opaque type Bag");
    assert_eq!(
        why("eq-bags"),
        "uses eq on Bag, which has canonical-via, in eq-bags"
    );
    assert_eq!(
        why("cmp-wr"),
        "uses compare on Wr, which has canonical-via, in cmp-wr"
    );
    assert_eq!(
        why("hash-wr"),
        "uses hash on Wr, which has canonical-via, in hash-wr"
    );
    assert_eq!(
        why("show-wr"),
        "uses show on Wr, which has canonical-via, in show-wr"
    );
    // Reached through a container's fields.
    assert_eq!(
        why("eq-wrs"),
        "uses eq on Wr, which has canonical-via, in eq-wrs"
    );
    // Instantiated inside a callee: the callee is named.
    assert_eq!(
        why("same-wr"),
        "uses eq on Wr, which has canonical-via, in same"
    );
    // Mentioning the types is fine: eq at Int.
    assert_eq!(declined(&mut c, "size-only"), None);
    assert_eq!(declined(&mut c, "wr-only"), None);
}

/// The same through `check`: canonical uses are not attempted, and mentioning the types is
/// proved. (Opaque inputs need the via harness to be sampled: Task 9, std's Map in Task 12.)
#[test]
fn check_does_not_prove_canonical_uses_and_proves_mentions() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = codebase();
    for n in ["eq-bags", "cmp-wr", "eq-wrs", "same-wr"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::NotAttempted, "{n}: {p:?}");
        assert!(
            p.reason
                .as_deref()
                .unwrap_or_default()
                .contains("canonical-via"),
            "{n}: {p:?}"
        );
    }
    for n in ["size-only", "wr-only"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
    }
}

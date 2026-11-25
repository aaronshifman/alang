use alang_store::*;

#[test]
#[ignore = "needs Task 8"]
fn a_property_that_performs_a_user_effect_is_refused() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(effect Ask (ask : (-> Int)))").unwrap();
    let e = cb.define("(law asks (fn (n) (eq (ask) n)))").unwrap_err();
    assert_eq!(e[0].code, "type.unhandled_effect");
    cb.define("(law handled (fn (n) (eq (handle (ask) (ask (k) (k n))) n)))")
        .unwrap();
}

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

#[test]
fn stored_schemes_keep_their_task_rows() {
    // H24's interim gap: a wrapper's task-row flag survives storing and reloading.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def go (fn (s f) (spawn s f)))").unwrap();
    let cx = cb.eval_context().unwrap();
    assert_eq!(cx.env().globals["go"].task_rows.len(), 1);
    cb.define("(def use (fn (s) (go s (fn () 1))))").unwrap();
    let cx = cb.eval_context().unwrap();
    assert!(cx.env().globals["use"].task_rows.is_empty());
}

#[test]
fn a_data_type_with_a_row_parameter_is_stored_and_reloaded() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data (Handler e) (H (-> Int (! e Int))))")
        .unwrap();
    cb.define("(def mk (fn () (H (fn (x) (+ x 1)))))").unwrap();
    cb.define("(def run (fn (h n) (match h ((H f) (f n)))))")
        .unwrap();
    let cx = cb.eval_context().unwrap();
    let d = cx.env().data("Handler").unwrap();
    assert_eq!(d.row_params, vec![true]);
    assert_eq!(d.ctors[0].scheme.rows, 1);
    let h = cb.view("Handler").unwrap().item;
    let g = cb.data_group(&h.hash).unwrap();
    assert_eq!(g[h.idx as usize].row_params, 0b1);
}

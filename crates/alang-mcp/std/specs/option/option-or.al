(namespace option)
(spec option-or : (forall (a) (-> (Option a) (Option a) (! [] (Option a))))
  (prop examples
    (fn ()
      (if (eq (option-or (Some 1) (Some 2)) (Some 1))
        (eq (option-or (the (Option Int) (None)) (None)) (None))
        false)))
  (prop none-first (fn (o) (eq (option-or (None) o) o)))
  (prop some-first (fn (x o) (eq (option-or (Some x) o) (Some x)))))

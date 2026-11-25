(namespace option)
(spec unwrap-or : (forall (a) (-> (Option a) a (! [] a))) (prop example (fn () (eq (unwrap-or (Some 1) 2) 1))) (prop none (fn (d) (eq (unwrap-or (None) d) d))) (prop some (fn (x d) (eq (unwrap-or (Some x) d) x))))

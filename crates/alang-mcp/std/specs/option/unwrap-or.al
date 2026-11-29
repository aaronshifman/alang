(namespace option)
(spec unwrap-or : (forall (a) (-> a (Option a) (! [] a))) (prop example (fn () (eq (unwrap-or 2 (Some 1)) 1))) (prop none (fn (d) (eq (unwrap-or d (None)) d))) (prop some (fn (x d) (eq (unwrap-or d (Some x)) x))))

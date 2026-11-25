(namespace result)
(spec result-or : (forall (a x) (-> (Result a x) (Result a x) (! [] (Result a x)))) (prop err-first (fn (x r) (eq (result-or (Err x) r) r))) (prop examples (fn () (if (eq (result-or (the (Result Int Int) (Ok 1)) (Ok 2)) (Ok 1)) (eq (result-or (the (Result Int Int) (Err 1)) (Err 2)) (Err 2)) false))) (prop ok-first (fn (v r) (eq (result-or (Ok v) r) (Ok v)))))

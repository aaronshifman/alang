(namespace list)
(spec last : (forall (a) (-> (List a) (! [] (Option a)))) (prop example (fn () (eq (last (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Some 3)))) (prop nil (fn () (eq (last (the (List Int) (Nil))) (None)))) (prop snoc (fn (xs x) (eq (last (append xs (Cons x (Nil)))) (Some x)))))

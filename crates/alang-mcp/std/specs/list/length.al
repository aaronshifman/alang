(namespace list)
(spec length : (forall (a) (-> (List a) (! [] Int))) (prop cons (fn (x xs) (eq (length (Cons x xs)) (+ 1 (length xs))))) (prop nil (fn () (eq (length (the (List Int) (Nil))) 0))) (prop three (fn () (eq (length (Cons 7 (Cons 8 (Cons 9 (Nil))))) 3))))

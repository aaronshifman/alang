(namespace list)
(spec fold : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e b)))
  (prop cons
    (fn (z x xs)
      (eq (fold (fn (acc y) (- acc y)) z (Cons x xs))
        (fold (fn (acc y) (- acc y)) (- z x) xs))))
  (prop example
    (fn () (eq (fold (fn (acc y) (- acc y)) 10 (Cons 1 (Cons 2 (Nil)))) 7)))
  (prop nil (fn (z) (eq (fold (fn (acc x) (- acc x)) z (Nil)) z))))

(namespace array)
(spec array-fold : (forall (a b e)
                     (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b)))
  (prop example
    (fn () (eq (array-fold (fn (acc y) (- acc y)) 10 (of 1 (Cons 2 (Nil)))) 7)))
  (prop is-list-fold
    (fn (z x xs)
      (eq (array-fold (fn (acc y) (- acc y)) z (of x xs))
        (fold (fn (acc y) (- acc y)) z (Cons x xs))))))

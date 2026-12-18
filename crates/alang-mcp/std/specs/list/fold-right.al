(namespace list)
(spec fold-right : (forall (a b e) (-> (-> a b (! e b)) b (List a) (! e b)))
  (prop cons
    (fn (z x xs)
      (eq (fold-right (fn (y acc) (- y acc)) z (Cons x xs))
        (- x (fold-right (fn (y acc) (- y acc)) z xs)))))
  (prop example
    (fn ()
      (eq (fold-right (fn (y acc) (- y acc)) 10 (Cons 1 (Cons 2 (Nil)))) 9)))
  (prop nil (fn (z) (eq (fold-right (fn (x acc) (- x acc)) z (Nil)) z))))

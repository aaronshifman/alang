(namespace list)
(spec any : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (prop cons
    (fn (x xs)
      (eq (any (fn (y) (> y 0)) (Cons x xs))
        (if (> x 0) true (any (fn (y) (> y 0)) xs)))))
  (prop examples
    (fn ()
      (if (any (fn (y) (> y 2)) (Cons 1 (Cons 3 (Nil))))
        (not (any (fn (y) (> y 5)) (Cons 1 (Cons 3 (Nil)))))
        false)))
  (prop nil (fn () (eq (any (fn (y) (> y 0)) (Nil)) false))))

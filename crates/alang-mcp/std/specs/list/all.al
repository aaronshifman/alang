(namespace list)
(spec all : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (prop cons
    (fn (x xs)
      (eq (all (fn (y) (> y 0)) (Cons x xs))
        (if (> x 0) (all (fn (y) (> y 0)) xs) false))))
  (prop examples
    (fn ()
      (if (all (fn (y) (> y 0)) (Cons 1 (Cons 3 (Nil))))
        (not (all (fn (y) (> y 2)) (Cons 1 (Cons 3 (Nil)))))
        false)))
  (prop nil (fn () (eq (all (fn (y) (> y 0)) (Nil)) true))))

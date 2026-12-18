(namespace list)
(spec filter : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (List a))))
  (prop cons
    (fn (x xs)
      (eq (filter (fn (y) (> y 0)) (Cons x xs))
        (if (> x 0)
          (Cons x (filter (fn (y) (> y 0)) xs))
          (filter (fn (y) (> y 0)) xs)))))
  (prop example
    (fn ()
      (eq (filter (fn (y) (> y 1)) (Cons 1 (Cons 2 (Cons 0 (Cons 3 (Nil))))))
        (Cons 2 (Cons 3 (Nil))))))
  (prop nil (fn () (eq (filter (fn (y) (> y 0)) (Nil)) (Nil)))))

(namespace list)
(spec map : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))
  (prop cons
    (fn (x xs)
      (eq (map (fn (y) (* y 2)) (Cons x xs))
        (Cons (* x 2) (map (fn (y) (* y 2)) xs)))))
  (prop length (fn (xs) (eq (length (map (fn (y) (- y 1)) xs)) (length xs))))
  (prop nil (fn () (eq (map (fn (x) (+ x 1)) (Nil)) (Nil)))))

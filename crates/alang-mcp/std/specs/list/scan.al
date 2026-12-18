(namespace list)
(spec scan : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e (List b))))
  (prop cons
    (fn (z x xs)
      (eq (scan (fn (acc y) (- acc y)) z (Cons x xs))
        (Cons z (scan (fn (acc y) (- acc y)) (- z x) xs)))))
  (prop last-is-fold
    (fn (z xs)
      (eq (last (scan (fn (acc y) (- acc y)) z xs))
        (Some (fold (fn (acc y) (- acc y)) z xs)))))
  (prop nil (fn (z) (eq (scan (fn (acc x) (- acc x)) z (Nil)) (Cons z (Nil))))))

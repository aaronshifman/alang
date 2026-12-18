(namespace list)
(spec dedup : (forall (a) (-> (List a) (! [] (List a))))
  (prop cons2
    (fn (a b s)
      (let ((x (% a 2)) (y (% b 2)) (r (map (fn (z) (% z 2)) s)))
        (eq (dedup (Cons x (Cons y r)))
          (if (eq x y) (dedup (Cons y r)) (Cons x (dedup (Cons y r))))))))
  (prop example
    (fn ()
      (eq (dedup (Cons 1 (Cons 1 (Cons 2 (Cons 1 (Nil))))))
        (Cons 1 (Cons 2 (Cons 1 (Nil)))))))
  (prop idempotent (fn (xs) (eq (dedup (dedup xs)) (dedup xs))))
  (prop nil (fn () (eq (dedup (the (List Int) (Nil))) (Nil))))
  (prop no-adjacent-equal
    (fn (xs) (no-adjacent-equal (dedup (map (fn (x) (% x 2)) xs)))))
  (prop single (fn (x) (eq (dedup (Cons x (Nil))) (Cons x (Nil))))))

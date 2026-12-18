(namespace list)
(spec sort-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List a))))
  (prop descending
    (fn (xs) (eq (sort-by (fn (x) (- -1 x)) xs) (reverse (sort xs)))))
  (prop example
    (fn ()
      (eq
        (sort-by (fn (x) (- 0 (* x x)))
          (Cons 1 (Cons -3 (Cons 2 (Cons 3 (Cons -1 (Nil)))))))
        (Cons -3 (Cons 3 (Cons 2 (Cons 1 (Cons -1 (Nil)))))))))
  (prop identity (fn (xs) (eq (sort-by (fn (x) x) xs) (insertion-sort xs))))
  (prop stable
    (fn (xs)
      (eq (sort-by (fn (x) (if (< x 0) 0 1)) xs)
        (append (filter (fn (x) (< x 0)) xs) (filter (fn (x) (>= x 0)) xs))))))

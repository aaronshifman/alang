(namespace list)
(spec group-by : (forall (a k e)
                   (-> (-> a (! e k)) (List a) (! e (List (Pair k (List a))))))
  (prop example
    (fn ()
      (eq
        (group-by (fn (x) (compare x 2))
          (Cons 1 (Cons 0 (Cons 3 (Cons 5 (Cons -4 (Nil)))))))
        (Cons (Pair -1 (Cons 1 (Cons 0 (Nil))))
          (Cons (Pair 1 (Cons 3 (Cons 5 (Nil))))
            (Cons (Pair -1 (Cons -4 (Nil))) (Nil)))))))
  (prop runs
    (fn (xs)
      (is-runs (fn (x) (compare x 0))
        xs
        (group-by (fn (x) (compare x 0)) xs)))))

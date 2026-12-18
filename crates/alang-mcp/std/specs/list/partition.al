(namespace list)
(spec partition : (forall (a e)
                    (-> (-> a (! e Bool))
                      (List a)
                      (! e (Pair (List a) (List a)))))
  (prop example
    (fn ()
      (eq (partition (fn (y) (> y 1)) (Cons 1 (Cons 2 (Cons 0 (Cons 3 (Nil))))))
        (Pair (Cons 2 (Cons 3 (Nil))) (Cons 1 (Cons 0 (Nil)))))))
  (prop filters
    (fn (xs)
      (eq (partition (fn (y) (> y 0)) xs)
        (Pair (filter (fn (y) (> y 0)) xs)
          (filter (fn (y) (not (> y 0))) xs))))))

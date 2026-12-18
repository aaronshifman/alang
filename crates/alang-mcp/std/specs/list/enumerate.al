(namespace list)
(spec enumerate : (forall (a) (-> (List a) (! [] (List (Pair Int a)))))
  (prop example
    (fn ()
      (eq (enumerate (Cons 7 (Cons 8 (Nil))))
        (Cons (Pair 0 7) (Cons (Pair 1 8) (Nil))))))
  (prop is-zip-range
    (fn (xs) (eq (enumerate xs) (zip (range 0 (length xs)) xs)))))

(namespace regex.internal)
(def complement-from : (-> Int
                         (List (Pair Int Int))
                         (! [] (List (Pair Int Int))))
  (fn (lo rs)
    (match rs
      ((Nil) (if (> lo max-scalar) (Nil) (Cons (Pair lo max-scalar) (Nil))))
      ((Cons (Pair a b) r)
        (if (< lo a)
          (Cons (Pair lo (- a 1)) (complement-from (+ b 1) r))
          (complement-from (+ b 1) r))))))

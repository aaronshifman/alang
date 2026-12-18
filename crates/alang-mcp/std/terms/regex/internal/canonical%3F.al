(namespace regex.internal)
(def canonical? : (-> (List (Pair Int Int)) (! [] Bool))
  (fn (rs)
    (match rs
      ((Nil) true)
      ((Cons (Pair a b) r)
        (if (<= a b)
          (match r
            ((Nil) true)
            ((Cons (Pair c _) _) (if (> c (+ b 1)) (canonical? r) false)))
          false)))))

(namespace list.internal)
(def no-adjacent-equal
  (fn (xs)
    (match xs
      ((Nil) true)
      ((Cons x r)
        (match r
          ((Nil) true)
          ((Cons y _) (if (eq x y) false (no-adjacent-equal r))))))))

(namespace set.internal)
(def ascending
  (fn (xs)
    (match xs
      ((Nil) true)
      ((Cons x r)
        (match r
          ((Nil) true)
          ((Cons y _) (if (< (compare x y) 0) (ascending r) false)))))))

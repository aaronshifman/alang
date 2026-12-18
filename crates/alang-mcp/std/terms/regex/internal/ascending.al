(namespace regex.internal)
(def ascending : (-> (List Int) (! [] Bool))
  (fn (xs)
    (match xs
      ((Nil) true)
      ((Cons x r)
        (match r
          ((Nil) true)
          ((Cons y _) (if (<= x y) (ascending r) false)))))))

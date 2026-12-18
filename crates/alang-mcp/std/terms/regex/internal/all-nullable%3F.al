(namespace regex.internal)
(def all-nullable? : (-> (List Ast) (! [] Bool))
  (fn (xs)
    (match xs
      ((Nil) true)
      ((Cons x r) (if (nullable? x) (all-nullable? r) false)))))

(namespace regex.internal)
(def any-nullable? : (-> (List Ast) (! [] Bool))
  (fn (xs)
    (match xs
      ((Nil) false)
      ((Cons x r) (if (nullable? x) true (any-nullable? r))))))

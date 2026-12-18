(namespace string.internal)
(def prefix?
  (fn (p xs)
    (match p
      ((Nil) true)
      ((Cons y q)
        (match xs
          ((Nil) false)
          ((Cons x r) (if (eq x y) (prefix? q r) false)))))))

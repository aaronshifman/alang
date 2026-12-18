(namespace list.internal)
(def half
  (fn (xs)
    (match xs
      ((Nil) 0)
      ((Cons _ r) (match r ((Nil) 0) ((Cons _ s) (+ 1 (half s))))))))

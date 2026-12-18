(namespace list.internal)
(def insert
  (fn (x xs)
    (match xs
      ((Nil) (Cons x (Nil)))
      ((Cons y r)
        (if (<= (compare x y) 0) (Cons x xs) (Cons y (insert x r)))))))

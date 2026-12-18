(namespace set.internal)
(def insert
  (fn (x xs)
    (match xs
      ((Nil) (Cons x (Nil)))
      ((Cons y r)
        (let ((c (compare x y)))
          (if (< c 0) (Cons x xs) (if (eq c 0) xs (Cons y (insert x r)))))))))

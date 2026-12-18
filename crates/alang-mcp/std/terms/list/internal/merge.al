(namespace list.internal)
(def merge
  (fn (xs ys)
    (match xs
      ((Nil) ys)
      ((Cons x r)
        (match ys
          ((Nil) xs)
          ((Cons y s)
            (match x
              ((Pair k _)
                (match y
                  ((Pair j _)
                    (if (<= (compare k j) 0)
                      (Cons x (merge r ys))
                      (Cons y (merge xs s)))))))))))))

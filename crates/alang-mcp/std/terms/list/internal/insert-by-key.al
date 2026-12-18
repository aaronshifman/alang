(namespace list.internal)
(def insert-by-key
  (fn (p ps)
    (match ps
      ((Nil) (Cons p (Nil)))
      ((Cons q r)
        (match p
          ((Pair k _)
            (match q
              ((Pair j _)
                (if (<= (compare k j) 0)
                  (Cons p ps)
                  (Cons q (insert-by-key p r)))))))))))

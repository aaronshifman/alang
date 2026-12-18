(namespace map.internal)
(def alist-get
  (fn (xs k)
    (match xs
      ((Nil) (None))
      ((Cons p r)
        (match p
          ((Pair j w) (if (eq (compare k j) 0) (Some w) (alist-get r k))))))))

(namespace map.internal)
(def alist-get (fn (xs k) (match xs ((Nil) (None)) ((Cons p r) (match p ((Pair j w) (if (eq k j) (Some w) (alist-get r k))))))))

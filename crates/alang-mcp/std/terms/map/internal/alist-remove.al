(namespace map.internal)
(def alist-remove (fn (xs k) (match xs ((Nil) xs) ((Cons p r) (match p ((Pair j _) (if (eq k j) r (Cons p (alist-remove r k)))))))))

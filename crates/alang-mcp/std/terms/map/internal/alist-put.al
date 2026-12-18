(namespace map.internal)
(def alist-put
  (fn (xs k v)
    (match xs
      ((Nil) (Cons (Pair k v) (Nil)))
      ((Cons p r)
        (match p
          ((Pair j w)
            (let ((c (compare k j)))
              (if (< c 0)
                (Cons (Pair k v) xs)
                (if (eq c 0)
                  (Cons (Pair k v) r)
                  (Cons p (alist-put r k v)))))))))))

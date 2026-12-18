(namespace map.internal)
(def alist-from-list
  (fn (kvs)
    (fold (fn (xs p) (match p ((Pair k v) (alist-put xs k v)))) (Nil) kvs)))

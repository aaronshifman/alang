(namespace map.internal)
(def glue
  (fn (l r)
    (match (min-view r)
      ((None) l)
      ((Some (Pair (Pair k v) r2)) (balance k v l r2)))))

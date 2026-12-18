(namespace map.internal)
(def min-view
  (fn (m)
    (match m
      ((MapLeaf) (None))
      ((MapNode _ k v l r)
        (match (min-view l)
          ((None) (Some (Pair (Pair k v) r)))
          ((Some (Pair kv l2)) (Some (Pair kv (balance k v l2 r)))))))))

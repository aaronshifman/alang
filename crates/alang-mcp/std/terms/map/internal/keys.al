(namespace map.internal)
(def keys
  (fn (acc m)
    (match m
      ((MapLeaf) acc)
      ((MapNode _ k _ l r) (keys (Cons k (keys acc r)) l)))))

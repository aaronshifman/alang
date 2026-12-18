(namespace map.internal)
(def values
  (fn (acc m)
    (match m
      ((MapLeaf) acc)
      ((MapNode _ _ v l r) (values (Cons v (values acc r)) l)))))

(namespace map.internal)
(def to-list
  (fn (acc m)
    (match m
      ((MapLeaf) acc)
      ((MapNode _ k v l r) (to-list (Cons (Pair k v) (to-list acc r)) l)))))

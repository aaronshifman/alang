(namespace map.internal)
(def balance-l (fn (k v l r) (match l ((MapNode _ k2 v2 ll lr) (if (heavy (map-size l) (map-size r)) (rotate-r k2 v2 ll lr k v r) (node k v l r))) ((MapLeaf) (node k v l r)))))

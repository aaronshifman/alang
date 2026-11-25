(namespace map.internal)
(def balance (fn (k v l r) (match r ((MapNode _ k2 v2 rl rr) (if (heavy (map-size r) (map-size l)) (rotate-l k v l k2 v2 rl rr) (balance-l k v l r))) ((MapLeaf) (balance-l k v l r)))))

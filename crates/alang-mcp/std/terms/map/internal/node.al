(namespace map.internal)
(def node (fn (k v l r) (MapNode (+ 1 (+ (map-size l) (map-size r))) k v l r)))

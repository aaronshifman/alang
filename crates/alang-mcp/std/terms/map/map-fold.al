(namespace map)
(def map-fold (fn (f acc m) (match m ((MapLeaf) acc) ((MapNode _ k v l r) (map-fold f (f (map-fold f acc l) k v) r)))))

(namespace map)
(def map-from-list (fn (kvs) (fold (fn (m p) (match p ((Pair k v) (map-put m k v)))) (MapLeaf) kvs)))

(namespace map)
(def map-from-list (fn (kvs) (fold (fn (m p) (match p ((Pair k v) (map-put k v m)))) (MapLeaf) kvs)))

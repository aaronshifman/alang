(namespace map)
(def map-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (Map k v))))
  (fn (kvs)
    (fold (fn (m p) (match p ((Pair k v) (map-put k v m)))) (MapLeaf) kvs)))

(namespace map)
(def map-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (Map k v) (! e b)))
  (fn (f acc m)
    (match m
      ((MapLeaf) acc)
      ((MapNode _ k v l r) (map-fold f (f (map-fold f acc l) k v) r)))))

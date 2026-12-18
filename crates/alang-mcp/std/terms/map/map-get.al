(namespace map)
(def map-get : (forall (k v) (-> k (Map k v) (! [] (Option v))))
  (fn (k m)
    (match m
      ((MapLeaf) (None))
      ((MapNode _ k2 v l r)
        (let ((c (compare k k2)))
          (if (< c 0) (map-get k l) (if (> c 0) (map-get k r) (Some v))))))))

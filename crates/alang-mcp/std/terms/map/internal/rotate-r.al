(namespace map.internal)
(def rotate-r
  (fn (k v l r)
    (match l
      ((MapNode _ k2 v2 ll lr)
        (match lr
          ((MapNode _ k3 v3 lrl lrr)
            (if (< (map-size lr) (* 2 (map-size ll)))
              (node k2 v2 ll (node k v lr r))
              (node k3 v3 (node k2 v2 ll lrl) (node k v lrr r))))
          ((MapLeaf) (node k2 v2 ll (node k v (MapLeaf) (MapLeaf))))))
      ((MapLeaf) (MapLeaf)))))

(namespace map.internal)
(def rotate-l
  (fn (k v l r)
    (match r
      ((MapNode _ k2 v2 rl rr)
        (match rl
          ((MapNode _ k3 v3 rll rlr)
            (if (< (map-size rl) (* 2 (map-size rr)))
              (node k2 v2 (node k v l rl) rr)
              (node k3 v3 (node k v l rll) (node k2 v2 rlr rr))))
          ((MapLeaf) (node k2 v2 (node k v (MapLeaf) (MapLeaf)) rr))))
      ((MapLeaf) (MapLeaf)))))

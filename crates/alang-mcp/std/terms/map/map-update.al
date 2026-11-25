(namespace map)
(def map-update (fn (f m k) (match m ((MapLeaf) (match (f (None)) ((None) m) ((Some v) (node k v m m)))) ((MapNode s k2 v2 l r) (let ((c (compare k k2))) (if (< c 0) (balance k2 v2 (map-update f l k) r) (if (> c 0) (balance k2 v2 l (map-update f r k)) (match (f (Some v2)) ((None) (glue l r)) ((Some v) (MapNode s k2 v l r))))))))))

(namespace map)
(def map-get (fn (m k) (match m ((MapLeaf) (None)) ((MapNode _ k2 v l r) (let ((c (compare k k2))) (if (< c 0) (map-get l k) (if (> c 0) (map-get r k) (Some v))))))))

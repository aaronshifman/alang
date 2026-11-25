(namespace map.internal)
(def run (fn (ops) (fold (fn (m x) (if (> x 0) (map-put m x x) (map-remove m (- 0 x)))) (MapLeaf) ops)))

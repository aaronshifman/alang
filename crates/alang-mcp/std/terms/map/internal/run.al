(namespace map.internal)
(def run
  (fn (ops)
    (fold (fn (m x) (if (> x 0) (map-put x x m) (map-remove (- 0 x) m)))
      (MapLeaf)
      ops)))

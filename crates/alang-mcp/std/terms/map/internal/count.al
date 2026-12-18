(namespace map.internal)
(def count
  (fn (m)
    (match m
      ((MapLeaf) 0)
      ((MapNode _ _ _ l r) (+ 1 (+ (count l) (count r)))))))

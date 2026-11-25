(namespace map)
(def map-to-list (fn (m) (reverse (map-fold (fn (acc k v) (Cons (Pair k v) acc)) (Nil) m))))

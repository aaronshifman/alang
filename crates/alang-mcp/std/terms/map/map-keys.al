(namespace map)
(def map-keys (fn (m) (reverse (map-fold (fn (acc k _) (Cons k acc)) (Nil) m))))

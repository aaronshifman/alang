(namespace map)
(def map-values (fn (m) (reverse (map-fold (fn (acc _ v) (Cons v acc)) (Nil) m))))

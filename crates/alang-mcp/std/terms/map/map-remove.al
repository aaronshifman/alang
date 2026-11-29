(namespace map)
(def map-remove (fn (k m) (map-update (fn (_) (None)) k m)))

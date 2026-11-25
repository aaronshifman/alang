(namespace map)
(def map-remove (fn (m k) (map-update (fn (_) (None)) m k)))

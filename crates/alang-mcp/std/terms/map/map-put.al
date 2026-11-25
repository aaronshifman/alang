(namespace map)
(def map-put (fn (m k v) (map-update (fn (_) (Some v)) m k)))

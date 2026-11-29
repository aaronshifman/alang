(namespace map)
(def map-put (fn (k v m) (map-update (fn (_) (Some v)) k m)))

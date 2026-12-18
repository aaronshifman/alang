(namespace map)
(def map-remove : (forall (k v) (-> k (Map k v) (! [] (Map k v))))
  (fn (k m) (map-update (fn (_) (None)) k m)))

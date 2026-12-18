(namespace map)
(def map-put : (forall (k v) (-> k v (Map k v) (! [] (Map k v))))
  (fn (k v m) (map-update (fn (_) (Some v)) k m)))

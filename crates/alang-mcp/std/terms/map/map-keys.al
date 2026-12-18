(namespace map)
(def map-keys : (forall (k v) (-> (Map k v) (! [] (List k))))
  (fn (m) (keys (Nil) m)))

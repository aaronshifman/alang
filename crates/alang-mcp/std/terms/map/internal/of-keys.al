(namespace map.internal)
(def of-keys (fn (ks) (map-from-list (map (fn (k) (Pair k k)) ks))))

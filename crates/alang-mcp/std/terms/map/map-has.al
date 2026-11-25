(namespace map)
(def map-has (fn (m k) (match (map-get m k) ((None) false) ((Some _) true))))

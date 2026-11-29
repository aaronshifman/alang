(namespace map)
(def map-has (fn (k m) (match (map-get k m) ((None) false) ((Some _) true))))

(namespace bytes)
(def bytes-starts-with : (-> Bytes Bytes (! [exn] Bool)) (fn (prefix b) (match (bytes-split-at (bytes-length prefix) b) ((Pair x _) (eq x prefix)))))

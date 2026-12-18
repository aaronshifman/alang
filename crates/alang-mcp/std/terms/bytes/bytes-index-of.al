(namespace bytes)
(def bytes-index-of : (-> Bytes Bytes (! [exn] (Option Int)))
  (fn (needle b) (index-from needle b 0)))

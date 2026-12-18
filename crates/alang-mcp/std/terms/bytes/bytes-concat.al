(namespace bytes)
(def bytes-concat : (-> (List Bytes) (! [] Bytes))
  (fn (bs) (internal.concat bs)))

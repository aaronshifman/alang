(namespace bytes.internal)
(def concat-model : (-> (List Bytes) (! [] Bytes))
  (fn (bs) (fold (fn (acc b) (bytes-append acc b)) #x"" bs)))

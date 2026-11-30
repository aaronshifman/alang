(namespace bytes.internal)
(def byte : (-> Int (! [exn] Bytes)) (fn (v) (bytes-slice v (+ v 1) table)))

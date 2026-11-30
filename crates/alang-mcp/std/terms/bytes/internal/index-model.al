(namespace bytes.internal)
(def index-model : (-> Bytes Bytes (! [exn] (Option Int))) (fn (n h) (find (fn (i) (bytes-starts-with n (bytes-slice i (bytes-length h) h))) (range 0 (+ (bytes-length h) 1)))))

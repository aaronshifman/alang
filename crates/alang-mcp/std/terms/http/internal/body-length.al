(namespace http.internal)
(def body-length (fn (req) (text 200 (from-int (bytes-length (req-body req))))))

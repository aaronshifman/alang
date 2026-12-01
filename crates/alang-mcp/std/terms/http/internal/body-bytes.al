(namespace http.internal)
(def body-bytes (fn (r) (first-pieces 1000 r)))

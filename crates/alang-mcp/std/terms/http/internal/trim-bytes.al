(namespace http.internal)
(def trim-bytes
  (fn (i e b) (let ((s (ows-start i e b))) (bytes-slice s (ows-end s e b) b))))

(namespace http.internal)
(def one-request (fn (p) (string->bytes (get-text p))))

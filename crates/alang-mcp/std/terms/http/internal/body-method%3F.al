(namespace http.internal)
(def body-method? (fn (m) (if (eq m "POST") true (eq m "PUT"))))

(namespace http.internal)
(def get (fn (p) (make-request "GET" p (Nil) #x"")))

(namespace http.internal)
(def connection-has
  (fn (hs t) (any (fn (f) (eq (lower f) t)) (fields hs "connection"))))

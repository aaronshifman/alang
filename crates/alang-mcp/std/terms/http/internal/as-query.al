(namespace http.internal)
(def as-query (fn (q) (if (eq q "") "" (as-seg q))))

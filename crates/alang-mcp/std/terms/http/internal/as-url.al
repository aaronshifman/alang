(namespace http.internal)
(def as-url (fn (m n ps q) (HttpUrl (as-host m) (below n 65536) (as-path ps) (if (eq q "") "" (as-seg q)))))

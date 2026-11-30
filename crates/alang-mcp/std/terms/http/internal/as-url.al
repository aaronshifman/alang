(namespace http.internal)
(def as-url (fn (sec m n ps q) (url-of (if sec "https" "http") (as-host m) (below n 65536) (as-path ps) (if (eq q "") "" (as-seg q)))))

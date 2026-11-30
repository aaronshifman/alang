(namespace http.internal)
(def default-port (fn (s) (if (eq s "https") 443 80)))

(namespace http.internal)
(def target (fn (path q) (if (eq q "") path (string-append path (string-append "?" q)))))

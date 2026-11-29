(namespace http.internal)
(def as-path (fn (ps) (string-append "/" (join "/" (map as-seg ps)))))

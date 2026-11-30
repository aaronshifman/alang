(namespace http.internal)
(def scheme-name (fn (s) (match s ((Http) "http") ((Https) "https"))))

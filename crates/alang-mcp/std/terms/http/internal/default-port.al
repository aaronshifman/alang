(namespace http.internal)
(def default-port (fn (s) (match s ((Http) 80) ((Https) 443))))

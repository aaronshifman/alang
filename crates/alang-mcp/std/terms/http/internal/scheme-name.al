(namespace http.internal)
(def scheme-name : (-> Scheme String)
  (fn (s) (match s ((Http) "http") ((Https) "https"))))

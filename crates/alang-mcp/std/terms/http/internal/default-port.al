(namespace http.internal)
(def default-port : (-> Scheme Int)
  (fn (s) (match s ((Http) 80) ((Https) 443))))

(namespace http)
(def get (fn (cl s) (match (url-parse s) ((Err e) (Err e)) ((Ok u) (request cl (HttpRequest "GET" u (Nil) #x""))))))

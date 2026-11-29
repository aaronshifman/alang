(namespace http)
(def get (fn (s cl) (match (url-parse s) ((Err e) (Err e)) ((Ok u) (request (HttpRequest "GET" u (Nil) #x"") cl)))))

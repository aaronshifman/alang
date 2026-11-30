(namespace http)
(def get : (-> String Client (! [io exn div async] (Result Response HttpError))) (fn (s cl) (match (url-parse s) ((Err e) (Err e)) ((Ok u) (request (HttpRequest "GET" u (Nil) #x"") cl)))))

(namespace http)
(def post (fn (s ct body cl) (match (url-parse s) ((Err e) (Err e)) ((Ok u) (request (HttpRequest "POST" u (Cons (Pair "Content-Type" ct) (Nil)) body) cl)))))

(namespace http)
(def post (fn (cl s ct body) (match (url-parse s) ((Err e) (Err e)) ((Ok u) (request cl (HttpRequest "POST" u (Cons (Pair "Content-Type" ct) (Nil)) body))))))

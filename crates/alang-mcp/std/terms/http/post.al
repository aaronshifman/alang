(namespace http)
(def post : (-> String
              String
              Bytes
              Client
              (! [io exn div async] (Result Response HttpError)))
  (fn (s ct body cl)
    (match (url-parse s)
      ((Err e) (Err e))
      ((Ok u)
        (request
          (HttpRequest "POST" u (Cons (Pair "Content-Type" ct) (Nil)) body)
          cl)))))

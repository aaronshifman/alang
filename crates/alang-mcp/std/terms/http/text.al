(namespace http)
(def text : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (fn (code s) (bytes code "text/plain; charset=utf-8" (string->bytes s))))

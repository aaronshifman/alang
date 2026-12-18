(namespace http)
(def html : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (fn (code s) (bytes code "text/html; charset=utf-8" (string->bytes s))))

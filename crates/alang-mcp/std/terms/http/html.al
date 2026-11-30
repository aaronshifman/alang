(namespace http)
(def html : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (code s) (SrvResponse code (Cons (Pair "Content-Type" "text/html; charset=utf-8") (Nil)) (BodyFull (string->bytes s)))))

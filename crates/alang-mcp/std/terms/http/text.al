(namespace http)
(def text : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (code s) (SrvResponse code (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (BodyFull (string->bytes s)))))

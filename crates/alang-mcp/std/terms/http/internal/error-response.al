(namespace http.internal)
(def error-response : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (c why) (SrvResponse c (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Connection" "close") (Nil))) (BodyFull (string->bytes why)))))

(namespace http.internal)
(spec error-response : (forall (e) (-> Int String (! [] (ServerResponse e)))) (prop examples (fn () (resp-is (error-response 400 "bad header") 400 (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Connection" "close") (Nil))) (string->bytes "bad header")))))

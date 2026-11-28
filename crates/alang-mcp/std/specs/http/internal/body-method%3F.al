(namespace http.internal)
(spec body-method? : (-> String (! [] Bool)) (prop examples (fn () (all (fn (p) (match p ((Pair m r) (eq (body-method? m) r)))) (Cons (Pair "POST" true) (Cons (Pair "PUT" true) (Cons (Pair "GET" false) (Cons (Pair "post" false) (Cons (Pair "HEAD" false) (Cons (Pair "PATCH" false) (Nil)))))))))))

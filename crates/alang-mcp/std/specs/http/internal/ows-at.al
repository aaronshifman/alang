(namespace http.internal)
(spec ows-at : (-> Int Bytes (! [exn] Bool)) (prop examples (fn () (all (fn (p) (match p ((Pair j r) (eq (ows-at j #x"6120091f21080a0d00") r)))) (Cons (Pair 0 false) (Cons (Pair 1 true) (Cons (Pair 2 true) (Cons (Pair 3 false) (Cons (Pair 4 false) (Cons (Pair 5 false) (Cons (Pair 6 false) (Cons (Pair 7 false) (Cons (Pair 8 false) (Nil))))))))))))))

(namespace http.internal)
(spec stack-bytes : (-> (List (Pair Int Bytes)) (! [] Bytes))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair st r) (eq (stack-bytes st) r))))
        (Cons (Pair (Nil) #x"")
          (Cons
            (Pair (Cons (Pair 0 #x"03") (Cons (Pair 1 #x"0102") (Nil)))
              #x"010203")
            (Cons (Pair (Cons (Pair 5 #x"01") (Nil)) #x"01") (Nil))))))))

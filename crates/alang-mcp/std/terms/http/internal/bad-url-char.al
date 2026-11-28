(namespace http.internal)
(def bad-url-char (fn (n) (int->char (match (nth (Cons 13 (Cons 10 (Cons 0 (Cons 32 (Cons 127 (Cons 9 (Nil))))))) (below n 6)) ((Some k) k) ((None) 120)))))

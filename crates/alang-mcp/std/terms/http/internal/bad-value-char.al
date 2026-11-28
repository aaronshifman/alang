(namespace http.internal)
(def bad-value-char (fn (n) (int->char (match (nth (Cons 13 (Cons 10 (Cons 0 (Cons 1 (Cons 31 (Cons 127 (Nil))))))) (below n 6)) ((Some k) k) ((None) 120)))))

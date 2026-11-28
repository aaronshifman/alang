(namespace http.internal)
(def bad-value-char (fn (n) (int->char (match (nth (Cons 13 (Cons 10 (Cons 0 (Nil)))) (below n 3)) ((Some k) k) ((None) 120)))))

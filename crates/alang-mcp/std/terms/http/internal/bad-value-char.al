(namespace http.internal)
(def bad-value-char
  (fn (n)
    (int->char
      (match (nth (below n 6)
               (Cons 13 (Cons 10 (Cons 0 (Cons 1 (Cons 31 (Cons 127 (Nil))))))))
        ((Some k) k)
        ((None) 120)))))

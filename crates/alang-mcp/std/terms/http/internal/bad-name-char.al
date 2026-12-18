(namespace http.internal)
(def bad-name-char
  (fn (n)
    (int->char
      (match (nth (below n 10)
               (Cons 13
                 (Cons 10
                   (Cons 0
                     (Cons 32
                       (Cons 58
                         (Cons 40
                           (Cons 34 (Cons 127 (Cons 233 (Cons 9 (Nil))))))))))))
        ((Some k) k)
        ((None) 120)))))

(namespace http.internal)
(def two
  (fn (first a b)
    (routes (if first (Cons a (Cons b (Nil))) (Cons b (Cons a (Nil)))))))

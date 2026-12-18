(namespace string.internal)
(def spaces
  (fn ()
    (from-chars
      (map int->char
        (Cons 32 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Nil)))))))))))

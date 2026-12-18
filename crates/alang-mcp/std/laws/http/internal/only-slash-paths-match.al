(namespace http.internal)
(law only-slash-paths-match
  (fn (w)
    (let ((r
            (routes
              (Cons (route-any "/:x" (tag 1))
                (Cons (route-any "/*r" (tag 2)) (Nil))))))
      (if (eq (pick "OPTIONS" "*" r) (NoRoute))
        (eq (pick "GET" (word w) r) (NoRoute))
        false))))

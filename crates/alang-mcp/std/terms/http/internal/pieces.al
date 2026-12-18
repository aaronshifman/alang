(namespace http.internal)
(def pieces
  (fn (xs)
    (let ((st (ref xs)))
      (fn ()
        (match (ref-get st)
          ((Nil) (None))
          ((Cons x rest) (let ((u (ref-set! rest st))) (Some x))))))))

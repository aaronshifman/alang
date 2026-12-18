(namespace http.internal)
(law timeout-keeps-chunks
  (fn (xs)
    (resp-is
      ((timeout-each 10
         (fn (req)
           (stream 200
             "x/y"
             (let ((p (pieces xs))) (fn () (let ((u (sleep 50))) (p unit)))))))
        (get "/"))
      200
      (Cons (Pair "Content-Type" "x/y") (Nil))
      (fold bytes-append #x"" xs))))

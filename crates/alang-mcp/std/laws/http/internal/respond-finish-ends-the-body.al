(namespace http.internal)
(law respond-finish-ends-the-body
  (fn (xs ys)
    (let ((ran (ref 0)))
      (let ((out
              (respond-test false
                (http-handler
                  (fn (req)
                    (let ((u (fold (fn (u b) (write b)) unit xs))
                          (u (http.finish))
                          (u (ref-set! 1 ran)))
                      (fold (fn (u b) (write b)) unit ys)))))))
        (if (eq (ref-get ran) 0)
          (eq out (respond-test false (respond-plain 200 (Nil) xs)))
          false)))))

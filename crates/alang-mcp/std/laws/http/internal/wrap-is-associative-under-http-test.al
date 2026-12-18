(namespace http.internal)
(law wrap-is-associative-under-http-test
  (fn (a b c w)
    (let ((req (make-request "GET" (string-append "/" (word w)) (Nil) #x"")))
      (eq (http-test req ((wrap (wrap (add a) (add b)) (add c)) echo))
        (http-test req ((wrap (add a) (wrap (add b) (add c))) echo))))))

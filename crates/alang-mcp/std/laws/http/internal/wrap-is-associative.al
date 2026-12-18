(namespace http.internal)
(law wrap-is-associative
  (fn (a b c w)
    (let ((req (make-request "GET" (string-append "/" (word w)) (Nil) #x"")))
      (eq (seen ((wrap (wrap (add a) (add b)) (add c)) echo) req)
        (seen ((wrap (add a) (wrap (add b) (add c))) echo) req)))))

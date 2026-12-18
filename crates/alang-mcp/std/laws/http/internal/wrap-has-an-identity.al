(namespace http.internal)
(law wrap-has-an-identity
  (fn (a w)
    (let ((req (make-request "GET" (string-append "/" (word w)) (Nil) #x""))
          (m (add a)))
      (if (eq (seen ((wrap ident m) echo) req) (seen (m echo) req))
        (eq (seen ((wrap m ident) echo) req) (seen (m echo) req))
        false))))

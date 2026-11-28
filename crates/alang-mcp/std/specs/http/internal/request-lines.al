(namespace http.internal)
(spec request-lines : (-> Request (! [exn] (List String))) (prop examples (fn () (all (fn (p) (match p ((Pair r t) (match r ((HttpRequest _ _ _ b) (eq (string->bytes (string-append (join (request-lines r) "\r\n") "\r\n\r\n")) (let ((x (string->bytes t))) (bytes-slice x 0 (- (bytes-length x) (bytes-length b)))))))))) (request-examples)))))

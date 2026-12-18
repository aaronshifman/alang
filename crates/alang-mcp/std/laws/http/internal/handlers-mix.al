(namespace http.internal)
(law handlers-mix
  (fn (w)
    (let ((id (word w)) (n (ref 0)))
      (let ((h
              (router-handler
                (routes
                  (Cons (route-get "/u/:id" echo-id)
                    (Cons
                      (route-post "/c"
                        (fn (req)
                          (let ((u (ref-set! (+ (ref-get n) 1) n)))
                            (text 200 (from-int (ref-get n))))))
                      (Nil)))))))
        (if (eq
              (body-bytes
                (h (make-request "GET" (string-append "/u/" id) (Nil) #x"")))
              (string->bytes id))
          (if (eq (body-bytes (h (make-request "POST" "/c" (Nil) #x"")))
                (string->bytes "1"))
            (eq (body-bytes (h (make-request "POST" "/c" (Nil) #x"")))
              (string->bytes "2"))
            false)
          false)))))

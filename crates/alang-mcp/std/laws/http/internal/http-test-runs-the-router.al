(namespace http.internal)
(law http-test-runs-the-router
  (fn (w)
    (let ((s (word w)))
      (eq
        (client-reads "GET"
          (http-test (make-request "GET" (string-append "/u/" s) (Nil) #x"")
            (router-handler
              (routes
                (Cons
                  (route-get "/u/:id"
                    (fn (req) (ok (unwrap-or "" (req-param "id" req)))))
                  (Nil))))))
        (Some (Pair 200 (string->bytes s)))))))

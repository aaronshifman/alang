(namespace http.internal)
(law respond-mixes-with-plain-routes
  (fn (w)
    (let ((s (string-append "w" (word w))))
      (let ((r
              (router-handler
                (routes
                  (Cons
                    (route-get "/e/:x"
                      (http-handler
                        (fn (req)
                          (write-text (unwrap-or "" (req-param "x" req))))))
                    (Cons
                      (route-get "/p/:x"
                        (fn (req) (ok (unwrap-or "" (req-param "x" req)))))
                      (Nil)))))))
        (eq
          (Pair (client-reads "GET" (http-test (get (string-append "/e/" s)) r))
            (client-reads "GET" (http-test (get (string-append "/p/" s)) r)))
          (Pair (Some (Pair 200 (string->bytes s)))
            (Some (Pair 200 (string->bytes s)))))))))

(namespace http)
(spec router-handler : (forall (e)
                         (-> (Router e)
                           (! []
                             (-> ServerRequest
                               (! [div exn | e] (ServerResponse e))))))
  (prop examples
    (fn ()
      (let ((r
              (routes
                (Cons (route-get "/u/:id" echo-id)
                  (Cons (route-post "/u/:id" (tag 201))
                    (Cons (route-put "/v" (tag 202)) (Nil))))))
            (call (fn (m p) ((router-handler r) (make-request m p (Nil) #x""))))
            (seen
              (fn (req)
                (let ((kv
                        (fn (ps)
                          (join "&"
                            (map
                              (fn (p)
                                (match p
                                  ((Pair k v)
                                    (string-append k (string-append "=" v)))))
                              ps)))))
                  (text 200
                    (join "|"
                      (Cons (req-method req)
                        (Cons (req-path req)
                          (Cons (req-raw-query req)
                            (Cons (kv (req-query req))
                              (Cons (kv (req-headers req))
                                (Cons (from-int (req-version req))
                                  (Cons (kv (req-params req)) (Nil))))))))))))))
        (all (fn (x) x)
          (Cons
            (resp-is (call "GET" "/u/a%20b")
              200
              (text-type "text/plain")
              (string->bytes "a b"))
            (Cons (eq (resp-status (call "POST" "/u/1")) 201)
              (Cons
                (resp-is (call "DELETE" "/u/1")
                  405
                  (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                    (Cons (Pair "Allow" "GET, HEAD, POST") (Nil)))
                  (string->bytes "Method Not Allowed"))
                (Cons
                  (eq (resp-headers (call "GET" "/v"))
                    (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                      (Cons (Pair "Allow" "PUT") (Nil))))
                  (Cons
                    (resp-is (call "GET" "/w")
                      404
                      (text-type "text/plain")
                      (string->bytes "Not Found"))
                    (Cons (eq (resp-status (call "OPTIONS" "*")) 404)
                      (Cons
                        (resp-is (call "HEAD" "/u/x")
                          200
                          (text-type "text/plain")
                          (string->bytes "x"))
                        (Cons
                          (eq
                            (body-bytes
                              ((router-handler
                                 (routes
                                   (Cons (route-any "/s/:a/*r" seen) (Nil))))
                                (make-request "PATCH"
                                  "/s/1/x%2Fy/z?q=1&w"
                                  (Cons (Pair "H" "v") (Nil))
                                  #x"")))
                            (string->bytes
                              "PATCH|/s/1/x%2Fy/z|q=1&w|q=1&w=|H=v|1|a=1&r=x/y/z"))
                          (Cons
                            (eq
                              (body-bytes
                                ((router-handler
                                   (routes
                                     (Cons (route-get "/u/:id" seen) (Nil))))
                                  (req-with (Nil)
                                    (Nil)
                                    (Cons (Pair "old" "1") (Nil))
                                    (make-request "GET" "/u/2" (Nil) #x""))))
                              (string->bytes "GET|/u/2||||1|id=2"))
                            (Nil))))))))))))))
  (prop params
    (fn (w)
      (let ((id (word w)))
        (eq
          (body-bytes
            ((router-handler (routes (Cons (route-get "/u/:id" echo-id) (Nil))))
              (make-request "GET" (string-append "/u/" id) (Nil) #x"")))
          (string->bytes id))))))

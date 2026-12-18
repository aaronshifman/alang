(namespace http)
(spec cors : (forall (e)
               (-> String
                 (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                 (! []
                   (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (prop examples
    (fn ()
      (let ((star (cors "*" echo))
            (one (cors "https://a.example" echo))
            (hdr (fn (h r) (resp-headers (h r)))))
        (all (fn (x) x)
          (Cons
            (eq (hdr star (internal.get "/"))
              (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                (Cons (Pair "Access-Control-Allow-Origin" "*") (Nil))))
            (Cons
              (resp-is
                (star
                  (options
                    (Cons (Pair "access-control-request-method" "PUT")
                      (Cons
                        (Pair "Access-Control-Request-Headers"
                          "x-a, content-type")
                        (Nil)))))
                204
                (Cons (Pair "Access-Control-Allow-Methods" cors-methods)
                  (Cons
                    (Pair "Access-Control-Allow-Headers" "x-a, content-type")
                    (Cons (Pair "Access-Control-Max-Age" "600")
                      (Cons (Pair "Access-Control-Allow-Origin" "*")
                        (Cons (Pair "Vary" "Access-Control-Request-Headers")
                          (Nil))))))
                #x"")
              (Cons
                (eq
                  (hdr one
                    (options
                      (Cons (Pair "Access-Control-Request-Method" "GET")
                        (Nil))))
                  (Cons (Pair "Access-Control-Allow-Methods" cors-methods)
                    (Cons (Pair "Access-Control-Max-Age" "600")
                      (Cons
                        (Pair "Access-Control-Allow-Origin" "https://a.example")
                        (Cons
                          (Pair "Vary" "Origin, Access-Control-Request-Headers")
                          (Nil))))))
                (Cons
                  (resp-is
                    (one
                      (options
                        (Cons (Pair "Origin" "https://a.example") (Nil))))
                    200
                    (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                      (Cons
                        (Pair "Access-Control-Allow-Origin" "https://a.example")
                        (Cons (Pair "Vary" "Origin") (Nil))))
                    (string->bytes "/"))
                  (Cons
                    (eq
                      (resp-status
                        (one
                          (make-request "GET"
                            "/"
                            (Cons (Pair "Access-Control-Request-Method" "GET")
                              (Nil))
                            #x"")))
                      200)
                    (Cons
                      (eq
                        (hdr
                          (cors "https://a.example"
                            (fn (req)
                              (with-header "Vary"
                                "Accept"
                                (with-header "access-control-allow-origin"
                                  "https://evil.example"
                                  (status 200)))))
                          (internal.get "/"))
                        (Cons
                          (Pair "Access-Control-Allow-Origin"
                            "https://a.example")
                          (Cons (Pair "Vary" "Accept, Origin") (Nil))))
                      (Cons
                        (eq
                          (hdr star
                            (options
                              (Cons (Pair "Access-Control-Request-Method" "GET")
                                (Cons
                                  (Pair "Access-Control-Request-Headers"
                                    (string-append "a"
                                      (char->string (int->char 1))))
                                  (Nil)))))
                          (Cons
                            (Pair "Access-Control-Allow-Methods" cors-methods)
                            (Cons (Pair "Access-Control-Max-Age" "600")
                              (Cons (Pair "Access-Control-Allow-Origin" "*")
                                (Cons
                                  (Pair "Vary" "Access-Control-Request-Headers")
                                  (Nil))))))
                        (Nil))))))))))))
  (prop preflight
    (fn (w)
      (let ((o (string-append "https://" (word w))) (m (word w)))
        (resp-is
          ((cors o (fn (req) (text 500 "called")))
            (options
              (Cons (Pair "Origin" o)
                (Cons (Pair "Access-Control-Request-Method" m) (Nil)))))
          204
          (Cons (Pair "Access-Control-Allow-Methods" cors-methods)
            (Cons (Pair "Access-Control-Max-Age" "600")
              (Cons (Pair "Access-Control-Allow-Origin" o)
                (Cons (Pair "Vary" "Origin, Access-Control-Request-Headers")
                  (Nil)))))
          #x""))))
  (prop simple
    (fn (w)
      (let ((o (string-append "https://" (word w))))
        (resp-is ((cors o echo) (internal.get "/x"))
          200
          (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
            (Cons (Pair "Access-Control-Allow-Origin" o)
              (Cons (Pair "Vary" "Origin") (Nil))))
          (string->bytes "/x"))))))

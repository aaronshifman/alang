(namespace http.internal)
(spec reason : (-> Int (! [] String))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair c r) (eq (reason c) r))))
        (Cons (Pair 100 "Continue")
          (Cons (Pair 101 "Switching Protocols")
            (Cons (Pair 200 "OK")
              (Cons (Pair 201 "Created")
                (Cons (Pair 202 "Accepted")
                  (Cons (Pair 204 "No Content")
                    (Cons (Pair 206 "Partial Content")
                      (Cons (Pair 301 "Moved Permanently")
                        (Cons (Pair 302 "Found")
                          (Cons (Pair 303 "See Other")
                            (Cons (Pair 304 "Not Modified")
                              (Cons (Pair 307 "Temporary Redirect")
                                (Cons (Pair 308 "Permanent Redirect")
                                  (Cons (Pair 400 "Bad Request")
                                    (Cons (Pair 401 "Unauthorized")
                                      (Cons (Pair 403 "Forbidden")
                                        (Cons (Pair 404 "Not Found")
                                          (Cons (Pair 405 "Method Not Allowed")
                                            (Cons (Pair 406 "Not Acceptable")
                                              (Cons (Pair 408 "Request Timeout")
                                                (Cons (Pair 409 "Conflict")
                                                  (Cons (Pair 410 "Gone")
                                                    (Cons
                                                      (Pair 411
                                                        "Length Required")
                                                      (Cons
                                                        (Pair 413
                                                          "Content Too Large")
                                                        (Cons
                                                          (Pair 414
                                                            "URI Too Long")
                                                          (Cons
                                                            (Pair 415
                                                              "Unsupported Media Type")
                                                            (Cons
                                                              (Pair 416
                                                                "Range Not Satisfiable")
                                                              (Cons
                                                                (Pair 417
                                                                  "Expectation Failed")
                                                                (Cons
                                                                  (Pair 418
                                                                    "I'm a teapot")
                                                                  (Cons
                                                                    (Pair 422
                                                                      "Unprocessable Content")
                                                                    (Cons
                                                                      (Pair 426
                                                                        "Upgrade Required")
                                                                      (Cons
                                                                        (Pair
                                                                          428
                                                                          "Precondition Required")
                                                                        (Cons
                                                                          (Pair
                                                                            429
                                                                            "Too Many Requests")
                                                                          (Cons
                                                                            (Pair
                                                                              431
                                                                              "Request Header Fields Too Large")
                                                                            (Cons
                                                                              (Pair
                                                                                500
                                                                                "Internal Server Error")
                                                                              (Cons
                                                                                (Pair
                                                                                  501
                                                                                  "Not Implemented")
                                                                                (Cons
                                                                                  (Pair
                                                                                    502
                                                                                    "Bad Gateway")
                                                                                  (Cons
                                                                                    (Pair
                                                                                      503
                                                                                      "Service Unavailable")
                                                                                    (Cons
                                                                                      (Pair
                                                                                        504
                                                                                        "Gateway Timeout")
                                                                                      (Cons
                                                                                        (Pair
                                                                                          505
                                                                                          "HTTP Version Not Supported")
                                                                                        (Cons
                                                                                          (Pair
                                                                                            0
                                                                                            "")
                                                                                          (Cons
                                                                                            (Pair
                                                                                              99
                                                                                              "")
                                                                                            (Cons
                                                                                              (Pair
                                                                                                102
                                                                                                "")
                                                                                              (Cons
                                                                                                (Pair
                                                                                                  199
                                                                                                  "")
                                                                                                (Cons
                                                                                                  (Pair
                                                                                                    203
                                                                                                    "")
                                                                                                  (Cons
                                                                                                    (Pair
                                                                                                      205
                                                                                                      "")
                                                                                                    (Cons
                                                                                                      (Pair
                                                                                                        299
                                                                                                        "")
                                                                                                      (Cons
                                                                                                        (Pair
                                                                                                          305
                                                                                                          "")
                                                                                                        (Cons
                                                                                                          (Pair
                                                                                                            412
                                                                                                            "")
                                                                                                          (Cons
                                                                                                            (Pair
                                                                                                              600
                                                                                                              "")
                                                                                                            (Cons
                                                                                                              (Pair
                                                                                                                -1
                                                                                                                "")
                                                                                                              (Cons
                                                                                                                (Pair
                                                                                                                  1000
                                                                                                                  "")
                                                                                                                (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

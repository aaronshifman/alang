(namespace http.internal)
(spec status-line : (-> Bytes (! [exn] (Option (Pair Int String))))
  (prop examples
    (fn ()
      (all
        (fn (p) (match p ((Pair s r) (eq (status-line (string->bytes s)) r))))
        (Cons (Pair "HTTP/1.1 200 OK" (Some (Pair 200 "OK")))
          (Cons (Pair "HTTP/1.0 404 Not Found" (Some (Pair 404 "Not Found")))
            (Cons (Pair "HTTP/1.1 200" (Some (Pair 200 "")))
              (Cons (Pair "HTTP/1.1 200 " (Some (Pair 200 "")))
                (Cons (Pair "HTTP/1.9 999 x y " (Some (Pair 999 "x y ")))
                  (Cons (Pair "HTTP/1.1 000 " (Some (Pair 0 "")))
                    (Cons (Pair "HTTP/1.1 abc" (None))
                      (Cons (Pair "HTTP/2.0 200 OK" (None))
                        (Cons (Pair "HTTP/1.x 200 OK" (None))
                          (Cons (Pair "HTTP/1.1  200 OK" (None))
                            (Cons (Pair "HTTP/1.1 20 OK" (None))
                              (Cons (Pair "HTTP/1.1 2000 OK" (None))
                                (Cons (Pair "HTTP/1.1 200OK" (None))
                                  (Cons (Pair "http/1.1 200 OK" (None))
                                    (Cons (Pair "HTTP/1.1 2x0 OK" (None))
                                      (Cons (Pair "HTTP/1.1 20x OK" (None))
                                        (Cons (Pair "HTTP/1.1 x00 OK" (None))
                                          (Cons (Pair "HTTP/1.1 /00 OK" (None))
                                            (Cons
                                              (Pair "HTTP/1.1 :00 OK" (None))
                                              (Cons
                                                (Pair "HTTP/1./ 200 OK" (None))
                                                (Cons
                                                  (Pair "HTTP/1.: 200 OK"
                                                    (None))
                                                  (Cons
                                                    (Pair "HTTP/1.1 20" (None))
                                                    (Cons (Pair "" (None))
                                                      (Cons
                                                        (Pair "HTTP/1.1\t200 OK"
                                                          (None))
                                                        (Cons
                                                          (Pair
                                                            "HTTP/1.1 123 \r"
                                                            (Some
                                                              (Pair 123 "\r")))
                                                          (Cons
                                                            (Pair
                                                              "HTTP/1.1 789 O\rK"
                                                              (Some
                                                                (Pair 789
                                                                  "O\rK")))
                                                            (Cons
                                                              (Pair
                                                                "XTTP/1.1 200 OK"
                                                                (None))
                                                              (Cons
                                                                (Pair
                                                                  "HTTP/1.1 200\tOK"
                                                                  (None))
                                                                (Cons
                                                                  (Pair
                                                                    "HTTP/1.1 19/ OK"
                                                                    (None))
                                                                  (Cons
                                                                    (Pair
                                                                      "HTTP/1.1 1:0 OK"
                                                                      (None))
                                                                    (Nil))))))))))))))))))))))))))))))))))
  (prop latin1
    (fn ()
      (eq (status-line #x"485454502f312e3120323030204fff")
        (Some (Pair 200 "Oÿ"))))))

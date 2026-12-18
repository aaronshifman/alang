(namespace http.internal)
(law stream-examples
  (fn ()
    (let ((h1
            "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n")
          (h0
            "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n")
          (az "abcdefghijklmnopqrstuvwxyz")
          (run (fn (s) (run-conn (gots (Cons s (Nil))) streamer))))
      (let ((body
              (join ""
                (Cons "1\r\na\r\n1a\r\n"
                  (Cons az (Cons "\r\n0\r\n\r\n" (Nil))))))
            (mid (Cons "abort GET /f: eval.panic: mid" (Nil))))
        (all (fn (x) x)
          (Cons
            (eq (run (string-append (get-text "/a") (get-text "/a")))
              (Pair
                (string->bytes
                  (join "" (Cons h1 (Cons body (Cons h1 (Cons body (Nil)))))))
                (Nil)))
            (Cons
              (eq (run (string-append (get-text "/f") (get-text "/a")))
                (Pair (string->bytes (string-append h1 "1\r\na\r\n")) mid))
              (Cons
                (eq
                  (run
                    (string-append "HEAD /h HTTP/1.1\r\nHost: h\r\n\r\n"
                      (get-text "/a")))
                  (Pair
                    (string->bytes
                      (join "" (Cons h1 (Cons h1 (Cons body (Nil))))))
                    (Nil)))
                (Cons
                  (eq
                    (run
                      "GET /a HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /a HTTP/1.0\r\n\r\n")
                    (Pair
                      (string->bytes
                        (join "" (Cons h0 (Cons "a" (Cons az (Nil))))))
                      (Nil)))
                  (Cons
                    (eq (run "GET /f HTTP/1.0\r\n\r\n")
                      (Pair (string->bytes (string-append h0 "a")) mid))
                    (Nil)))))))))))

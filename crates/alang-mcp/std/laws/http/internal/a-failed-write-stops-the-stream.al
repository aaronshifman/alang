(namespace http.internal)
(law a-failed-write-stops-the-stream
  (fn ()
    (let ((calls (ref 0))
          (handled (ref 0))
          (h1
            "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n"))
      (let ((app
              (fn (req)
                (let ((v (ref-set! (+ (ref-get handled) 1) handled)))
                  (stream 200
                    "x/y"
                    (let ((p (pieces (Cons #x"61" (Cons #x"62" (Nil))))))
                      (fn ()
                        (let ((u (ref-set! (+ (ref-get calls) 1) calls)))
                          (p unit))))))))
            (reads
              (gots
                (Cons (string-append (get-text "/") (get-text "/")) (Nil)))))
        (let ((r
                (run-io server-defaults
                  0
                  (+ (bytes-length (string->bytes h1)) 6)
                  false
                  false
                  false
                  reads
                  app)))
          (eq (Pair r (Pair (ref-get calls) (ref-get handled)))
            (Pair (Pair (string->bytes (string-append h1 "1\r\na\r\n")) (Nil))
              (Pair 2 1))))))))

(namespace http.internal)
(def parses-back
  (fn (pr n reason hs body extra cuts lf)
    (match (sample-response n reason hs body)
      ((HttpResponse code why hs2 b)
        (let ((k (bytes-length b))
              (e (bytes-length extra))
              (big 1000000)
              (cl
                (HttpResponse code
                  why
                  (append hs2
                    (Cons
                      (Pair (if lf "content-length" "Content-Length")
                        (from-int (bytes-length b)))
                      (Nil)))
                  b))
              (te-hs
                (append hs2
                  (Cons
                    (Pair (if lf "Transfer-Encoding" "transfer-encoding")
                      (if lf "gzip, Chunked" "chunked"))
                    (Nil)))))
          (let ((te (HttpResponse code why te-hs b))
                (cl-bytes (print-response cl lf))
                (te-bytes
                  (bytes-append
                    (print-response (HttpResponse code why te-hs #x"") lf)
                    (chunk b cuts hs2 lf (not lf))))
                (close-bytes (print-response (HttpResponse code why hs2 b) lf))
                (closed
                  (HttpDone (HttpResponse code why hs2 (bytes-append b extra))
                    #x"")))
            (let ((checks
                    (fn (mx bytes want)
                      (let ((p (response-parser "GET" mx))
                            (whole (bytes-append bytes extra)))
                        (if (eq (feed pr p (Cons whole (Nil))) want)
                          (eq (feed pr p (cut-into whole cuts)) want)
                          false)))))
              (all (fn (x) x)
                (Cons (checks big cl-bytes (HttpDone cl extra))
                  (Cons (checks big te-bytes (HttpDone te extra))
                    (Cons (checks big close-bytes closed)
                      (Cons (checks k cl-bytes (HttpDone cl extra))
                        (Cons (checks k te-bytes (HttpDone te extra))
                          (Cons (checks (+ k e) close-bytes closed)
                            (Cons
                              (if (> k 0)
                                (checks (- k 1) cl-bytes (HttpTooLarge))
                                true)
                              (Cons
                                (if (> k 0)
                                  (checks (- k 1) te-bytes (HttpTooLarge))
                                  true)
                                (Cons
                                  (if (> (+ k e) 0)
                                    (checks (- (+ k e) 1)
                                      close-bytes
                                      (HttpTooLarge))
                                    true)
                                  (Cons
                                    (eq
                                      (feed pr
                                        (response-parser "HEAD" big)
                                        (Cons (bytes-append cl-bytes extra)
                                          (Nil)))
                                      (HttpDone
                                        (HttpResponse code
                                          why
                                          (match cl ((HttpResponse _ _ h _) h))
                                          #x"")
                                        (bytes-append b extra)))
                                    (Cons
                                      (checks big
                                        (bytes-append
                                          (string->bytes
                                            (if lf
                                              "HTTP/1.1 100 Continue\nX: 1\n\n"
                                              "HTTP/1.1 199 \r\n\r\n"))
                                          cl-bytes)
                                        (HttpDone cl extra))
                                      (Nil))))))))))))))))))))

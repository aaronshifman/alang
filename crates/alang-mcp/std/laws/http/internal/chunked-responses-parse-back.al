(namespace http.internal)
(law chunked-responses-parse-back
  (fn (pieces)
    (let ((bs (map string->bytes pieces)))
      (eq
        (client-reads "GET"
          (http-test-raw (one-request "/")
            (fn (req) (stream 200 "text/plain" (internal.pieces bs)))))
        (Some (Pair 200 (fold bytes-append #x"" bs)))))))

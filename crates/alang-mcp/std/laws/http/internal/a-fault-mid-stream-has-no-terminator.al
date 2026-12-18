(namespace http.internal)
(law a-fault-mid-stream-has-no-terminator
  (fn ()
    (let ((out
            (http-test-raw (one-request "/")
              (fn (req)
                (stream 200
                  "text/plain"
                  (let ((n (ref 0)))
                    (fn ()
                      (if (eq (ref-get n) 0)
                        (let ((u (ref-set! 1 n))) (Some #x"61"))
                        (panic "mid")))))))))
      (eq (client-reads "GET" out) (None)))))

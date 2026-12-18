(namespace http.internal)
(law a-body-marks-busy-once
  (fn ()
    (let ((run
            (fn (ss)
              (run-io server-defaults
                0
                4611686018427387903
                true
                false
                false
                (gots ss)
                body-length))))
      (all (fn (x) x)
        (Cons
          (eq
            (run
              (Cons "POST /e HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\n"
                (Cons "a" (Cons "b" (Cons "c" (Nil))))))
            (Pair (expect-text 200 "3" false)
              (Cons "idle"
                (Cons "idle read"
                  (Cons "busy"
                    (Cons "read"
                      (Cons "read"
                        (Cons "read"
                          (Cons "busy"
                            (Cons "idle" (Cons "idle read" (Nil))))))))))))
          (Cons
            (eq
              (run
                (Cons "POST /e HTTP/1.1\r\nHo"
                  (Cons "st: h\r\nContent-Length: 2\r\n\r\n"
                    (Cons "a" (Cons "b" (Nil))))))
              (Pair (expect-text 200 "2" false)
                (Cons "idle"
                  (Cons "idle read"
                    (Cons "read"
                      (Cons "busy"
                        (Cons "read"
                          (Cons "read"
                            (Cons "busy"
                              (Cons "idle" (Cons "idle read" (Nil))))))))))))
            (Nil)))))))

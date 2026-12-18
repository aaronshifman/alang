(namespace http.internal)
(law closing-lingers
  (fn ()
    (let ((run
            (fn (ss)
              (match (run-io server-defaults
                       0
                       4611686018427387903
                       true
                       false
                       false
                       (gots ss)
                       streamer)
                ((Pair _ lines) lines)))))
      (all (fn (x) x)
        (Cons
          (eq (run (Cons "GET / HTTP/1.1\r\n\r\n" (Nil)))
            (Cons "idle" (Cons "idle read" (Cons "linger" (Nil)))))
          (Cons
            (eq
              (run
                (Cons
                  "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 99999999\r\n\r\nabc"
                  (Nil)))
              (Cons "idle" (Cons "idle read" (Cons "linger" (Nil)))))
            (Cons
              (eq
                (run
                  (Cons
                    "GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
                    (Nil)))
                (Cons "idle"
                  (Cons "idle read"
                    (Cons "busy" (Cons "busy" (Cons "linger" (Nil)))))))
              (Cons
                (eq (run (Cons (get-text "/f") (Nil)))
                  (Cons "idle"
                    (Cons "idle read"
                      (Cons "busy"
                        (Cons "busy"
                          (Cons "abort GET /f: eval.panic: mid"
                            (Cons "linger" (Nil))))))))
                (Cons
                  (eq (run (Cons (get-text "/a") (Nil)))
                    (Cons "idle"
                      (Cons "idle read"
                        (Cons "busy"
                          (Cons "busy"
                            (Cons "idle" (Cons "idle read" (Nil))))))))
                  (Cons (eq (run (Nil)) (Cons "idle" (Cons "idle read" (Nil))))
                    (Nil)))))))))))

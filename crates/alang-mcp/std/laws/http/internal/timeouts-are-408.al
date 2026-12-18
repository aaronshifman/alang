(namespace http.internal)
(law timeouts-are-408
  (fn ()
    (let ((get (gots (Cons (get-text "/a") (Nil)))) (none (Pair #x"" (Nil))))
      (all (fn (x) x)
        (Cons
          (eq (run-conn (append get (Cons (TimedOut) get)) echo)
            (Pair (expect-text 200 "/a" false) (Nil)))
          (Cons (eq (run-conn (Cons (TimedOut) get) echo) none)
            (Cons
              (eq
                (run-conn
                  (append (gots (Cons "GET /a HTTP/1.1\r\nHo" (Nil)))
                    (Cons (TimedOut) (Nil)))
                  echo)
                (Pair (expect-error 408 "request timeout") (Nil)))
              (Cons
                (eq
                  (run-reads (server-opts 999 999 10 99 1) false false get slow)
                  (Pair (expect-error 408 "request timeout") (Nil)))
                (Cons
                  (eq
                    (run-reads (server-opts 999 999 100 99 1)
                      false
                      false
                      (append get get)
                      slow)
                    (Pair
                      (bytes-append (expect-text 200 "late" false)
                        (expect-text 200 "late" false))
                      (Nil)))
                  (Nil))))))))))

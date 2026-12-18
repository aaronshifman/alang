(namespace http.internal)
(law request-time-starts-at-the-first-byte
  (fn ()
    (let ((reads
            (gots (Cons "GET /a HTTP/1.1\r\nHo" (Cons "st: h\r\n\r\n" (Nil)))))
          (big 4611686018427387903))
      (all (fn (x) x)
        (Cons
          (eq (run-io server-defaults 0 big true false false reads echo)
            (Pair (expect-text 200 "/a" false)
              (Cons "idle"
                (Cons "idle read"
                  (Cons "read"
                    (Cons "busy"
                      (Cons "busy" (Cons "idle" (Cons "idle read" (Nil))))))))))
          (Cons
            (eq
              (run-io (server-opts 999 999 120 999 1)
                60
                big
                false
                false
                false
                reads
                slow)
              (Pair (expect-text 200 "late" false) (Nil)))
            (Cons
              (eq
                (run-io (server-opts 999 999 100 999 1)
                  60
                  big
                  false
                  false
                  false
                  reads
                  slow)
                (Pair (expect-error 408 "request timeout") (Nil)))
              (Nil))))))))

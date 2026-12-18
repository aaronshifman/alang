(namespace http.internal)
(law write-failures-close
  (fn ()
    (let ((seen (ref (Nil))))
      (let ((app
              (fn (req)
                (let ((u (ref-set! (Cons (req-path req) (ref-get seen)) seen)))
                  (text 200 (req-path req)))))
            (two
              (gots
                (Cons (string-append (get-text "/a") (get-text "/b")) (Nil))))
            (head-a (bytes-length (expect-text 200 "/a" false))))
        (let ((run
                (fn (room reads)
                  (let ((u (ref-set! (Nil) seen)))
                    (let ((r
                            (run-io server-defaults
                              0
                              room
                              false
                              false
                              false
                              reads
                              app)))
                      (Pair r (ref-get seen)))))))
          (all (fn (x) x)
            (Cons
              (eq (run (- head-a 2) two)
                (Pair
                  (Pair
                    (bytes-slice 0 (- head-a 2) (expect-text 200 "/a" false))
                    (Nil))
                  (Cons "/a" (Nil))))
              (Cons (eq (run 10 two) (Pair (Pair #x"" (Nil)) (Cons "/a" (Nil))))
                (Cons
                  (eq
                    (run 0
                      (gots
                        (Cons
                          "POST /c HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\n"
                          (Cons "x" (Nil)))))
                    (Pair (Pair #x"" (Nil)) (Nil)))
                  (Nil))))))))))

(namespace http.internal)
(law send-pieces-says-whole
  (fn ()
    (let ((send
            (fn (chunked room f)
              (let ((out (ref #x"")) (lines (ref (Nil))))
                (let ((r
                        (send-pieces
                          (mem-io 0 room false false false (Nil) out lines)
                          no-request
                          chunked
                          f)))
                  (Pair r (Pair (ref-get out) (ref-get lines)))))))
          (ok (fn () (pieces (Cons #x"61" (Nil)))))
          (bad
            (fn ()
              (let ((n (ref 0)))
                (fn ()
                  (if (eq (ref-get n) 0)
                    (let ((u (ref-set! 1 n))) (Some #x"61"))
                    (panic "mid"))))))
          (big 4611686018427387903)
          (body
            (fn (s)
              (let ((out (ref #x"")) (lines (ref (Nil))))
                (let ((r
                        (send-body
                          (mem-io 0
                            4611686018427387903
                            false
                            false
                            false
                            (Nil)
                            out
                            lines)
                          no-request
                          s)))
                  (Pair r (ref-get out))))))
          (abort (Cons "abort GET /: eval.panic: mid" (Nil))))
      (all (fn (x) x)
        (Cons (eq (send false big (ok unit)) (Pair true (Pair #x"61" (Nil))))
          (Cons
            (eq (send true big (ok unit))
              (Pair true (Pair (string->bytes "1\r\na\r\n0\r\n\r\n") (Nil))))
            (Cons
              (eq (send false big (bad unit)) (Pair false (Pair #x"61" abort)))
              (Cons
                (eq (send true big (bad unit))
                  (Pair false (Pair (string->bytes "1\r\na\r\n") abort)))
                (Cons
                  (eq (send false 0 (ok unit)) (Pair false (Pair #x"" (Nil))))
                  (Cons (eq (body (SendRaw (ok unit))) (Pair false #x"61"))
                    (Cons
                      (eq (body (SendChunked (ok unit)))
                        (Pair true (string->bytes "1\r\na\r\n0\r\n\r\n")))
                      (Nil))))))))))))

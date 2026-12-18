(namespace regex.internal)
(spec hex-braced : (-> Int
                     (List (Pair Int Int))
                     Int
                     Int
                     (! []
                       (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (hex-braced 5 (scalars "41}x") 0 0)
            (Ok (Pair 65 (tail-of "41}x" 3))))
          (Cons
            (eq (hex-braced 5 (scalars "10FFFF}") 0 0)
              (Ok (Pair 1114111 (Nil))))
            (Cons (eq (hex-braced 5 (scalars "Af}") 0 0) (Ok (Pair 175 (Nil))))
              (Cons (eq (hex-braced 5 (scalars "1}") 4 1) (Ok (Pair 65 (Nil))))
                (Cons
                  (eq (hex-braced 5 (scalars "}") 0 0)
                    (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
                  (Cons
                    (eq (hex-braced 5 (scalars "1234567}") 0 0)
                      (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
                    (Cons
                      (eq (hex-braced 5 (scalars "4g}") 0 0)
                        (Err (RegexError 5 "bad \\x{…}: 1 to 6 hex digits")))
                      (Cons
                        (eq (hex-braced 5 (scalars "110000}") 0 0)
                          (Err
                            (RegexError 5
                              "bad \\x{…}: not a Unicode scalar value")))
                        (Cons
                          (eq (hex-braced 5 (scalars "d800}") 0 0)
                            (Err
                              (RegexError 5
                                "bad \\x{…}: not a Unicode scalar value")))
                          (Cons
                            (eq (hex-braced 5 (scalars "41") 0 0)
                              (Err (RegexError 5 "bad \\x{…}: missing }")))
                            (Nil))))))))))))))
  (prop reads
    (fn (x)
      (let ((v (gen-scalar x)))
        (eq (hex-braced 0 (scalars (string-append (hex v) "}")) 0 0)
          (Ok (Pair v (Nil))))))))

(namespace regex.internal)
(spec hex-escape : (-> Int
                     (List (Pair Int Int))
                     (! []
                       (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (hex-escape 3 (scalars "41x")) (Ok (Pair 65 (tail-of "41x" 2))))
          (Cons (eq (hex-escape 3 (scalars "fF")) (Ok (Pair 255 (Nil))))
            (Cons (eq (hex-escape 3 (scalars "0a")) (Ok (Pair 10 (Nil))))
              (Cons (eq (hex-escape 3 (scalars "40")) (Ok (Pair 64 (Nil))))
                (Cons
                  (eq (hex-escape 3 (scalars "{e9}x"))
                    (Ok (Pair 233 (tail-of "{e9}x" 4))))
                  (Cons
                    (eq (hex-escape 3 (scalars "{}"))
                      (Err (RegexError 3 "bad \\x{…}: 1 to 6 hex digits")))
                    (Cons
                      (eq (hex-escape 3 (scalars "4g"))
                        (Err
                          (RegexError 3
                            "bad \\x escape: two hex digits or {…}")))
                      (Cons
                        (eq (hex-escape 3 (scalars "g4"))
                          (Err
                            (RegexError 3
                              "bad \\x escape: two hex digits or {…}")))
                        (Cons
                          (eq (hex-escape 3 (scalars "4"))
                            (Err
                              (RegexError 3
                                "bad \\x escape: two hex digits or {…}")))
                          (Cons
                            (eq (hex-escape 3 (Nil))
                              (Err
                                (RegexError 3
                                  "bad \\x escape: two hex digits or {…}")))
                            (Nil)))))))))))))))

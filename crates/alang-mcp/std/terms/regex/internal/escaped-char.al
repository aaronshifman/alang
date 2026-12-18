(namespace regex.internal)
(def escaped-char : (-> Int
                      Int
                      (List (Pair Int Int))
                      (! [exn]
                        (Result (Pair Int (List (Pair Int Int))) RegexError)))
  (fn (at c r)
    (if (eq c 110)
      (Ok (Pair 10 r))
      (if (eq c 116)
        (Ok (Pair 9 r))
        (if (eq c 114)
          (Ok (Pair 13 r))
          (if (eq c 102)
            (Ok (Pair 12 r))
            (if (eq c 118)
              (Ok (Pair 11 r))
              (if (eq c 120)
                (hex-escape at r)
                (if (punct? c)
                  (Ok (Pair c r))
                  (err at
                    (string-append "unknown escape \\"
                      (char->string (int->char c)))))))))))))

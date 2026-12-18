(namespace http.internal)
(spec header : (-> Bytes (! [exn] (Option (Pair String String))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (header (string->bytes s)) r))))
        (Cons (Pair "X:1" (Some (Pair "X" "1")))
          (Cons (Pair "X:  a b \t" (Some (Pair "X" "a b")))
            (Cons (Pair "X:" (Some (Pair "X" "")))
              (Cons (Pair ":v" (None))
                (Cons (Pair "X Y: 1" (None))
                  (Cons (Pair "X :1" (None))
                    (Cons (Pair "X\t:1" (None))
                      (Cons (Pair "é: 1" (None))
                        (Cons (Pair "~!: 1" (Some (Pair "~!" "1")))
                          (Cons
                            (Pair
                              (string-append "X"
                                (string-append (char->string (int->char 127))
                                  ": 1"))
                              (None))
                            (Cons (Pair " X: 1" (None))
                              (Cons (Pair "NoColon" (None))
                                (Cons (Pair "X: a\rb" (None))
                                  (Cons (Pair "X: a\nb" (None))
                                    (Cons (Pair "X:\r" (None))
                                      (Cons (Pair "::v" (None))
                                        (Cons
                                          (Pair "X: a:b"
                                            (Some (Pair "X" "a:b")))
                                          (Cons (Pair "" (None))
                                            (Cons
                                              (Pair "Ab: é"
                                                (Some (Pair "Ab" "é")))
                                              (Cons
                                                (Pair
                                                  (string-append
                                                    (char->string
                                                      (int->char 31))
                                                    ": 1")
                                                  (None))
                                                (Cons
                                                  (Pair
                                                    (string-append "a"
                                                      (string-append
                                                        (char->string
                                                          (int->char 31))
                                                        ": 1"))
                                                    (None))
                                                  (Nil)))))))))))))))))))))))))
  (prop latin1 (fn () (eq (header #x"583a20ff") (Some (Pair "X" "ÿ"))))))

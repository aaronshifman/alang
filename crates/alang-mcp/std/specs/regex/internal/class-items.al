(namespace regex.internal)
(spec class-items : (-> Int
                      (List (Pair Int Int))
                      (List (Pair Int Int))
                      Bool
                      (! [exn div]
                        (Result
                          (Pair (List (Pair Int Int)) (List (Pair Int Int)))
                          RegexError)))
  (prop examples
    (fn ()
      (let ((z (scalars "z")) (one (fn (c) (Cons (Pair c c) (Nil)))))
        (list.all (fn (b) b)
          (Cons
            (eq (class-items 0 (scalars "a]z") (Nil) true)
              (Ok (Pair (one 97) (tail-of "a]z" 2))))
            (Cons
              (eq (class-items 0 (scalars "]a]z") (Nil) true)
                (Ok (Pair (Cons (Pair 97 97) (one 93)) (tail-of "]a]z" 3))))
              (Cons
                (eq (class-items 0 (scalars "]z") (one 5) false)
                  (Ok (Pair (one 5) (tail-of "]z" 1))))
                (Cons
                  (eq (class-items 0 (scalars "a-c]z") (Nil) true)
                    (Ok (Pair (Cons (Pair 97 99) (Nil)) (tail-of "a-c]z" 4))))
                  (Cons
                    (eq (class-items 0 (scalars "a-a]") (Nil) true)
                      (Ok (Pair (one 97) (Nil))))
                    (Cons
                      (eq (class-items 0 (scalars "a-]") (Nil) true)
                        (Ok (Pair (Cons (Pair 45 45) (one 97)) (Nil))))
                      (Cons
                        (eq
                          (class-items 0
                            (scalars "\\d\\x41-\\x{5a}]")
                            (Nil)
                            true)
                          (Ok (Pair (Cons (Pair 65 90) digit-ranges) (Nil))))
                        (Cons
                          (eq (class-items 0 (tail-of "[c-a]" 1) (Nil) true)
                            (Err
                              (RegexError 1
                                "bad class range: start above end")))
                          (Cons
                            (eq (class-items 0 (tail-of "[a-\\d]" 1) (Nil) true)
                              (Err
                                (RegexError 3
                                  "bad class range: a class escape cannot end a range")))
                            (Cons
                              (eq
                                (class-items 0 (tail-of "[a-\\q]" 1) (Nil) true)
                                (Err (RegexError 3 "unknown escape \\q")))
                              (Cons
                                (eq
                                  (class-items 0 (tail-of "[\\q]" 1) (Nil) true)
                                  (Err (RegexError 1 "unknown escape \\q")))
                                (Cons
                                  (eq
                                    (class-items 0
                                      (tail-of "[\\d-z]" 1)
                                      (Nil)
                                      true)
                                    (Err
                                      (RegexError 3
                                        "bad class range: a class escape cannot start a range")))
                                  (Cons
                                    (eq
                                      (class-items 0
                                        (tail-of "[\\d-]" 1)
                                        (Nil)
                                        true)
                                      (Ok
                                        (Pair (Cons (Pair 45 45) digit-ranges)
                                          (Nil))))
                                    (Cons
                                      (eq
                                        (class-items 0
                                          (scalars "a-")
                                          (Nil)
                                          true)
                                        (Err (RegexError 0 "missing ]")))
                                      (Cons
                                        (eq
                                          (class-items 0
                                            (scalars "a-\\x7a]")
                                            (Nil)
                                            true)
                                          (Ok
                                            (Pair (Cons (Pair 97 122) (Nil))
                                              (Nil))))
                                        (Cons
                                          (eq
                                            (class-items 0
                                              (scalars "\\nx]")
                                              (Nil)
                                              true)
                                            (Ok
                                              (Pair
                                                (Cons (Pair 120 120) (one 10))
                                                (Nil))))
                                          (Cons
                                            (eq
                                              (class-items 0
                                                (scalars "a\\d]")
                                                (Nil)
                                                true)
                                              (Ok
                                                (Pair
                                                  (Cons (Pair 48 57) (one 97))
                                                  (Nil))))
                                            (Cons
                                              (eq
                                                (class-items 0
                                                  (scalars "\\d]x")
                                                  (Nil)
                                                  true)
                                                (Ok
                                                  (Pair digit-ranges
                                                    (tail-of "\\d]x" 3))))
                                              (Cons
                                                (eq
                                                  (class-items 0
                                                    (tail-of "[a-c" 1)
                                                    (Nil)
                                                    true)
                                                  (Err
                                                    (RegexError 0 "missing ]")))
                                                (Cons
                                                  (eq
                                                    (class-items 0
                                                      (tail-of "[\\d" 1)
                                                      (Nil)
                                                      true)
                                                    (Err
                                                      (RegexError 0
                                                        "missing ]")))
                                                  (Cons
                                                    (eq
                                                      (class-items 0
                                                        (Nil)
                                                        (Nil)
                                                        false)
                                                      (Err
                                                        (RegexError 0
                                                          "missing ]")))
                                                    (Nil)))))))))))))))))))))))))))

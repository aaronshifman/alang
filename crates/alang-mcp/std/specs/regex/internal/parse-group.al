(namespace regex.internal)
(spec parse-group : (-> Int
                      (List (Pair Int Int))
                      Int
                      (List (Pair String Int))
                      Bool
                      (! [exn div] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((ns (Cons (Pair "n" 1) (Nil))) (a (lit false 97)))
        (list.all (fn (b) b)
          (Cons
            (eq (parse-group 2 (scalars "a)z") 3 ns false)
              (Ok (Pair (AGroup 4 a) (St (tail-of "a)z" 2) 4 ns false))))
            (Cons
              (eq (parse-group 2 (scalars "(?i)a)a") 3 ns false)
                (Ok
                  (Pair (AGroup 4 (lit true 97))
                    (St (tail-of "(?i)a)a" 6) 4 ns false))))
              (Cons
                (eq (parse-group 2 (scalars "?:a)z") 3 ns true)
                  (Ok (Pair (lit true 97) (St (tail-of "?:a)z" 4) 3 ns true))))
                (Cons
                  (eq (parse-group 2 (scalars "?<m>a)z") 3 ns false)
                    (Ok
                      (Pair (AGroup 4 a)
                        (St (tail-of "?<m>a)z" 6)
                          4
                          (Cons (Pair "m" 4) ns)
                          false))))
                  (Cons
                    (eq (parse-group 2 (scalars "?<m>(a))z") 3 ns false)
                      (Ok
                        (Pair (AGroup 4 (AGroup 5 a))
                          (St (tail-of "?<m>(a))z" 8)
                            5
                            (Cons (Pair "m" 4) ns)
                            false))))
                    (Cons
                      (eq (parse-group 2 (scalars "?<n>a)") 3 ns false)
                        (Err (RegexError 2 "duplicate group name n")))
                      (Cons
                        (eq (parse-group 2 (scalars "?<1>a)") 3 ns false)
                          (Err
                            (RegexError 2
                              "a group name starts with a letter or _")))
                        (Cons
                          (eq (parse-group 2 (scalars "?P<m>a)") 3 ns false)
                            (Err
                              (RegexError 2
                                "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
                          (Cons
                            (eq (parse-group 2 (scalars "?") 3 ns false)
                              (Err
                                (RegexError 2
                                  "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
                            (Cons
                              (eq (parse-group 2 (scalars "?i") 3 ns false)
                                (Err (RegexError 2 "missing )")))
                              (Cons
                                (eq (parse-group 2 (scalars "?<ab") 3 ns false)
                                  (Err
                                    (RegexError 2
                                      "missing > after the group name")))
                                (Cons
                                  (eq (parse-group 2 (scalars "?ix") 3 ns false)
                                    (Err
                                      (RegexError 2
                                        "unsupported group: (?:…), (?<name>…) and (?i) are supported")))
                                  (Cons
                                    (eq (parse-group 2 (scalars "a") 3 ns false)
                                      (Err (RegexError 2 "missing )")))
                                    (Cons
                                      (eq
                                        (parse-group 2
                                          (scalars "?:a")
                                          3
                                          ns
                                          false)
                                        (Err (RegexError 2 "missing )")))
                                      (Cons
                                        (eq
                                          (parse-group 2
                                            (scalars "?<m>a")
                                            3
                                            ns
                                            false)
                                          (Err (RegexError 2 "missing )")))
                                        (Nil)))))))))))))))))))))

(namespace regex.internal)
(spec parse : (-> String
                (! [exn]
                  (Result (Pair Ast (Pair Int (List (Pair String Int))))
                    RegexError)))
  (prop errors
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair src (Pair at why))
                (eq (parse src) (Err (RegexError at why))))))
          (Cons (Pair "(a" (Pair 0 "missing )"))
            (Cons (Pair "a)" (Pair 1 "unmatched )"))
              (Cons (Pair "é)" (Pair 2 "unmatched )"))
                (Cons
                  (Pair "*a" (Pair 0 "missing argument to repetition operator"))
                  (Cons
                    (Pair "{2}"
                      (Pair 0 "missing argument to repetition operator"))
                    (Cons
                      (Pair "a|{1,}"
                        (Pair 2 "missing argument to repetition operator"))
                      (Cons
                        (Pair "({0,3})"
                          (Pair 1 "missing argument to repetition operator"))
                        (Cons
                          (Pair "a**"
                            (Pair 2
                              "bad repetition operator: a repetition of a repetition"))
                          (Cons
                            (Pair "a{1001}"
                              (Pair 1 "repetition count above 1000"))
                            (Cons
                              (Pair "a{3,2}"
                                (Pair 1 "bad repetition range: min above max"))
                              (Cons (Pair "[a" (Pair 0 "missing ]"))
                                (Cons
                                  (Pair "[z-a]"
                                    (Pair 1 "bad class range: start above end"))
                                  (Cons
                                    (Pair "[é\\w-z]"
                                      (Pair 5
                                        "bad class range: a class escape cannot start a range"))
                                    (Cons
                                      (Pair "(?<x>a)(?<9>b)"
                                        (Pair 10
                                          "a group name starts with a letter or _"))
                                      (Cons (Pair "a(?i" (Pair 1 "missing )"))
                                        (Cons
                                          (Pair "\\q"
                                            (Pair 0 "unknown escape \\q"))
                                          (Cons
                                            (Pair "é\\" (Pair 2 "trailing \\"))
                                            (Cons
                                              (Pair "(?P<x>a)"
                                                (Pair 0
                                                  "unsupported group: (?:…), (?<name>…) and (?i) are supported"))
                                              (Cons
                                                (Pair "(?<x>a)(?<x>b)"
                                                  (Pair 7
                                                    "duplicate group name x"))
                                                (Cons
                                                  (Pair "\\x{110000}"
                                                    (Pair 0
                                                      "bad \\x{…}: not a Unicode scalar value"))
                                                  (Nil)))))))))))))))))))))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (parse "ab")
            (Ok
              (Pair (ACat (Cons (lit false 97) (Cons (lit false 98) (Nil))))
                (Pair 0 (Nil)))))
          (Cons
            (eq (parse "a|b*?")
              (Ok
                (Pair
                  (AAlt
                    (Cons (lit false 97)
                      (Cons (ARep 0 -1 false (lit false 98)) (Nil))))
                  (Pair 0 (Nil)))))
            (Cons
              (eq (parse "(?<x>a)(b)")
                (Ok
                  (Pair
                    (ACat
                      (Cons (AGroup 1 (lit false 97))
                        (Cons (AGroup 2 (lit false 98)) (Nil))))
                    (Pair 2 (Cons (Pair "x" 1) (Nil))))))
              (Cons
                (eq (parse "(?<x>a)(?<y>b)")
                  (Ok
                    (Pair
                      (ACat
                        (Cons (AGroup 1 (lit false 97))
                          (Cons (AGroup 2 (lit false 98)) (Nil))))
                      (Pair 2 (Cons (Pair "x" 1) (Cons (Pair "y" 2) (Nil)))))))
                (Cons
                  (eq (parse "(?i)k")
                    (Ok
                      (Pair
                        (AClass false
                          (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
                        (Pair 0 (Nil)))))
                  (Cons
                    (eq (parse "k")
                      (Ok
                        (Pair (AClass false (Cons (Pair 107 107) (Nil)))
                          (Pair 0 (Nil)))))
                    (Cons
                      (eq (parse "[^a-c\\d]")
                        (Ok
                          (Pair
                            (AClass true
                              (Cons (Pair 48 57) (Cons (Pair 97 99) (Nil))))
                            (Pair 0 (Nil)))))
                      (Cons
                        (eq (parse "a{2,3}")
                          (Ok
                            (Pair (ARep 2 3 true (lit false 97))
                              (Pair 0 (Nil)))))
                        (Cons
                          (eq (parse "a{,3}")
                            (Ok
                              (Pair
                                (ACat
                                  (Cons (lit false 97)
                                    (Cons (lit false 123)
                                      (Cons (lit false 44)
                                        (Cons (lit false 51)
                                          (Cons (lit false 125) (Nil)))))))
                                (Pair 0 (Nil)))))
                          (Cons
                            (eq (parse "é.")
                              (Ok
                                (Pair
                                  (ACat
                                    (Cons (lit false 233)
                                      (Cons
                                        (AClass true (Cons (Pair 10 10) (Nil)))
                                        (Nil))))
                                  (Pair 0 (Nil)))))
                            (Cons
                              (eq (parse "")
                                (Ok (Pair (AEmpty) (Pair 0 (Nil)))))
                              (Cons
                                (eq (parse "{x")
                                  (Ok
                                    (Pair
                                      (ACat
                                        (Cons (lit false 123)
                                          (Cons (lit false 120) (Nil))))
                                      (Pair 0 (Nil)))))
                                (Nil)))))))))))))))))

(namespace regex.internal)
(spec parse-repeat : (-> Ast St (! [] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((a (lit false 97)) (ns (Cons (Pair "n" 1) (Nil))))
        (list.all (fn (b) b)
          (map
            (fn (c)
              (match c
                ((Pair src want)
                  (eq (parse-repeat a (St (tail-of src 1) 3 ns true)) want))))
            (Cons (Pair "ab" (Ok (Pair a (St (tail-of "ab" 1) 3 ns true))))
              (Cons
                (Pair "a*b"
                  (Ok
                    (Pair (ARep 0 -1 true a) (St (tail-of "a*b" 2) 3 ns true))))
                (Cons
                  (Pair "a*?b"
                    (Ok
                      (Pair (ARep 0 -1 false a)
                        (St (tail-of "a*?b" 3) 3 ns true))))
                  (Cons
                    (Pair "a+"
                      (Ok (Pair (ARep 1 -1 true a) (St (Nil) 3 ns true))))
                    (Cons
                      (Pair "a??"
                        (Ok (Pair (ARep 0 1 false a) (St (Nil) 3 ns true))))
                      (Cons
                        (Pair "a{2,3}b"
                          (Ok
                            (Pair (ARep 2 3 true a)
                              (St (tail-of "a{2,3}b" 6) 3 ns true))))
                        (Cons
                          (Pair "a{1000}"
                            (Ok
                              (Pair (ARep 1000 1000 true a)
                                (St (Nil) 3 ns true))))
                          (Cons
                            (Pair "a{0,1000}"
                              (Ok
                                (Pair (ARep 0 1000 true a)
                                  (St (Nil) 3 ns true))))
                            (Cons
                              (Pair "a{2,2}"
                                (Ok
                                  (Pair (ARep 2 2 true a)
                                    (St (Nil) 3 ns true))))
                              (Cons
                                (Pair "a{,3}"
                                  (Ok
                                    (Pair a
                                      (St (tail-of "a{,3}" 1) 3 ns true))))
                                (Cons
                                  (Pair "a{1001}"
                                    (Err
                                      (RegexError 1
                                        "repetition count above 1000")))
                                  (Cons
                                    (Pair "a{2,1001}"
                                      (Err
                                        (RegexError 1
                                          "repetition count above 1000")))
                                    (Cons
                                      (Pair "a{1001,}"
                                        (Err
                                          (RegexError 1
                                            "repetition count above 1000")))
                                      (Cons
                                        (Pair "a{3,2}"
                                          (Err
                                            (RegexError 1
                                              "bad repetition range: min above max")))
                                        (Cons
                                          (Pair "a{1,0}"
                                            (Err
                                              (RegexError 1
                                                "bad repetition range: min above max")))
                                          (Cons
                                            (Pair "a{0,0}"
                                              (Ok
                                                (Pair (ARep 0 0 true a)
                                                  (St (Nil) 3 ns true))))
                                            (Cons
                                              (Pair "a**"
                                                (Err
                                                  (RegexError 2
                                                    "bad repetition operator: a repetition of a repetition")))
                                              (Cons
                                                (Pair "a*?+"
                                                  (Err
                                                    (RegexError 3
                                                      "bad repetition operator: a repetition of a repetition")))
                                                (Cons
                                                  (Pair "a{2}{3}"
                                                    (Err
                                                      (RegexError 4
                                                        "bad repetition operator: a repetition of a repetition")))
                                                  (Nil))))))))))))))))))))))))))

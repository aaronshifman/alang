(namespace regex.internal)
(spec parse-cat : (-> St
                    (List Ast)
                    (! [exn div] (Result (Pair (List Ast) St) RegexError)))
  (prop examples
    (fn ()
      (let ((a (lit false 97)) (ns (Cons (Pair "n" 1) (Nil))))
        (list.all (fn (x) x)
          (Cons
            (eq (parse-cat (St (scalars "b*c|d") 3 ns false) (Cons a (Nil)))
              (Ok
                (Pair
                  (Cons a
                    (Cons (ARep 0 -1 true (lit false 98))
                      (Cons (lit false 99) (Nil))))
                  (St (tail-of "b*c|d" 3) 3 ns false))))
            (Cons
              (eq (parse-cat (St (scalars "b)") 3 ns true) (Nil))
                (Ok
                  (Pair (Cons (lit true 98) (Nil))
                    (St (tail-of "b)" 1) 3 ns true))))
              (Cons
                (eq (parse-cat (St (scalars "b(?i)c") 3 ns false) (Nil))
                  (Ok
                    (Pair (Cons (lit false 98) (Cons (lit true 99) (Nil)))
                      (St (Nil) 3 ns true))))
                (Cons
                  (eq (parse-cat (St (Nil) 3 ns false) (Cons a (Nil)))
                    (Ok (Pair (Cons a (Nil)) (St (Nil) 3 ns false))))
                  (Cons
                    (eq (parse-cat (st-of "a?") (Nil))
                      (Ok
                        (Pair (Cons (ARep 0 1 true a) (Nil))
                          (St (Nil) 0 (Nil) false))))
                    (Cons
                      (eq (parse-cat (st-of "a*+") (Nil))
                        (Err
                          (RegexError 2
                            "bad repetition operator: a repetition of a repetition")))
                      (Cons
                        (eq (parse-cat (st-of "a\\") (Nil))
                          (Err (RegexError 1 "trailing \\")))
                        (Cons
                          (eq (parse-cat (st-of "é*") (Nil))
                            (Ok
                              (Pair
                                (Cons (ARep 0 -1 true (lit false 233)) (Nil))
                                (St (Nil) 0 (Nil) false))))
                          (Cons
                            (eq (parse-cat (st-of "é+") (Nil))
                              (Ok
                                (Pair
                                  (Cons (ARep 1 -1 true (lit false 233)) (Nil))
                                  (St (Nil) 0 (Nil) false))))
                            (Cons
                              (eq (parse-cat (st-of "(?i)*") (Nil))
                                (Err
                                  (RegexError 4
                                    "missing argument to repetition operator")))
                              (Cons
                                (eq (parse-cat (st-of "a|+") (Nil))
                                  (Ok
                                    (Pair (Cons (lit false 97) (Nil))
                                      (St (tail-of "a|+" 1) 0 (Nil) false))))
                                (Cons
                                  (eq (parse-cat (st-of "+") (Nil))
                                    (Err
                                      (RegexError 0
                                        "missing argument to repetition operator")))
                                  (Cons
                                    (eq (parse-cat (st-of "?") (Nil))
                                      (Err
                                        (RegexError 0
                                          "missing argument to repetition operator")))
                                    (Cons
                                      (eq (parse-cat (st-of "{2}") (Nil))
                                        (Err
                                          (RegexError 0
                                            "missing argument to repetition operator")))
                                      (Cons
                                        (eq (parse-cat (st-of "{2") (Nil))
                                          (Ok
                                            (Pair
                                              (Cons (lit false 123)
                                                (Cons (lit false 50) (Nil)))
                                              (St (Nil) 0 (Nil) false))))
                                        (Cons
                                          (eq (parse-cat (st-of "a2}") (Nil))
                                            (Ok
                                              (Pair
                                                (Cons (lit false 97)
                                                  (Cons (lit false 50)
                                                    (Cons (lit false 125)
                                                      (Nil))))
                                                (St (Nil) 0 (Nil) false))))
                                          (Cons
                                            (eq
                                              (parse-cat (st-of "é{1,}") (Nil))
                                              (Ok
                                                (Pair
                                                  (Cons
                                                    (ARep 1
                                                      -1
                                                      true
                                                      (lit false 233))
                                                    (Nil))
                                                  (St (Nil) 0 (Nil) false))))
                                            (Cons
                                              (eq
                                                (parse-cat (st-of "é?*") (Nil))
                                                (Err
                                                  (RegexError 3
                                                    "bad repetition operator: a repetition of a repetition")))
                                              (Nil))))))))))))))))))))))))

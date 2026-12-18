(namespace regex.internal)
(spec print-ast : (-> Ast (! [exn] String))
  (prop examples
    (fn ()
      (let ((a (lit false 97)) (b (lit false 98)))
        (list.all (fn (x) x)
          (Cons (eq (print-ast (AEmpty)) "(?:)")
            (Cons (eq (print-ast (AAssert 0)) "^")
              (Cons (eq (print-ast (AAssert 1)) "$")
                (Cons (eq (print-ast (AAssert 2)) "\\b")
                  (Cons
                    (eq
                      (print-ast
                        (ACat
                          (Cons a
                            (Cons (AAlt (Cons a (Cons b (Nil))))
                              (Cons b (Nil))))))
                      "a(?:a|b)b")
                    (Cons
                      (eq
                        (print-ast
                          (AAlt
                            (Cons a
                              (Cons (ACat (Cons a (Cons b (Nil))))
                                (Cons (AEmpty) (Nil))))))
                        "a|ab|(?:)")
                      (Cons (eq (print-ast (ARep 0 -1 true a)) "a*")
                        (Cons
                          (eq (print-ast (ARep 1 -1 false (AGroup 1 a)))
                            "(a)+?")
                          (Cons
                            (eq
                              (print-ast
                                (ARep 0 1 true (ACat (Cons a (Cons b (Nil))))))
                              "(?:ab)?")
                            (Cons
                              (eq (print-ast (ARep 2 3 true (AAssert 0)))
                                "(?:^){2,3}")
                              (Cons
                                (eq
                                  (print-ast
                                    (AGroup 1 (AAlt (Cons a (Cons b (Nil))))))
                                  "(a|b)")
                                (Nil))))))))))))))))
  (prop parses
    (fn (x y)
      (let ((a (lit false (gen-scalar x)))
            (b (AClass true (Cons (Pair 48 (+ 48 (abs (% y 9)))) (Nil))))
            (ast
              (ACat
                (Cons
                  (AGroup 1 (AAlt (Cons a (Cons (ARep 0 -1 false b) (Nil)))))
                  (Cons
                    (ARep 2
                      (+ 2 (abs (% y 3)))
                      true
                      (ACat (Cons a (Cons (AAssert 2) (Nil)))))
                    (Nil))))))
        (eq (parse (print-ast ast)) (Ok (Pair ast (Pair 1 (Nil)))))))))

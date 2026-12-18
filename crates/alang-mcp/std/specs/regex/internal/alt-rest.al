(namespace regex.internal)
(spec alt-rest : (-> St
                   (List Ast)
                   (! [exn div] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((a (lit false 97))
            (b (lit false 98))
            (ns (Cons (Pair "n" 1) (Nil))))
        (list.all (fn (x) x)
          (Cons
            (eq (alt-rest (St (scalars ")") 3 ns true) (Cons a (Nil)))
              (Ok (Pair a (St (scalars ")") 3 ns true))))
            (Cons
              (eq (alt-rest (St (scalars "|b)") 3 ns true) (Cons a (Nil)))
                (Ok
                  (Pair (AAlt (Cons a (Cons (lit true 98) (Nil))))
                    (St (tail-of "|b)" 2) 3 ns true))))
              (Cons
                (eq (alt-rest (St (scalars "|b|") 0 (Nil) false) (Cons a (Nil)))
                  (Ok
                    (Pair (AAlt (Cons a (Cons b (Cons (AEmpty) (Nil)))))
                      (St (Nil) 0 (Nil) false))))
                (Cons
                  (eq
                    (alt-rest (St (scalars "|b") 0 (Nil) false)
                      (Cons b (Cons a (Nil))))
                    (Ok
                      (Pair (AAlt (Cons a (Cons b (Cons b (Nil)))))
                        (St (Nil) 0 (Nil) false))))
                  (Cons
                    (eq
                      (alt-rest (St (scalars "|?") 0 (Nil) false)
                        (Cons a (Nil)))
                      (Err
                        (RegexError 1
                          "missing argument to repetition operator")))
                    (Nil)))))))))))

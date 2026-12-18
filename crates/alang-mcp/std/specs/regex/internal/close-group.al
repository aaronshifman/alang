(namespace regex.internal)
(spec close-group : (-> Int
                      (Result (Pair Ast St) RegexError)
                      Bool
                      (-> Ast (! [] Ast))
                      (! [] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (let ((ns (Cons (Pair "n" 1) (Nil))) (wrap (fn (b) (AGroup 7 b))))
        (list.all (fn (b) b)
          (Cons
            (eq
              (close-group 2
                (Ok (Pair (AEmpty) (St (scalars ")z") 3 ns true)))
                false
                wrap)
              (Ok (Pair (AGroup 7 (AEmpty)) (St (tail-of ")z" 1) 3 ns false))))
            (Cons
              (eq
                (close-group 2
                  (Ok (Pair (AEmpty) (St (scalars ")") 3 ns false)))
                  true
                  wrap)
                (Ok (Pair (AGroup 7 (AEmpty)) (St (Nil) 3 ns true))))
              (Cons
                (eq
                  (close-group 2
                    (Ok (Pair (AEmpty) (St (scalars "|)") 3 ns true)))
                    false
                    wrap)
                  (Err (RegexError 2 "missing )")))
                (Cons
                  (eq
                    (close-group 2
                      (Ok (Pair (AEmpty) (St (Nil) 3 ns true)))
                      false
                      wrap)
                    (Err (RegexError 2 "missing )")))
                  (Cons
                    (eq (close-group 2 (Err (RegexError 5 "x")) false wrap)
                      (Err (RegexError 5 "x")))
                    (Nil)))))))))))

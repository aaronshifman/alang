(namespace regex.internal)
(spec states : (-> Ast (! [] (Result Int RegexError)))
  (prop examples
    (fn ()
      (let ((a (lit false 97)))
        (list.all (fn (x) x)
          (Cons (eq (states a) (Ok 4))
            (Cons (eq (states (AEmpty)) (Ok 3))
              (Cons (eq (states (ARep 9997 9997 true a)) (Ok 10000))
                (Cons
                  (eq (states (ARep 9998 9998 true a))
                    (Err
                      (RegexError 0
                        "pattern too large: 10001 states (the limit is 10000)")))
                  (Cons
                    (eq
                      (states
                        (ARep 1000
                          1000
                          true
                          (ARep 1000 1000 true (ARep 1000 1000 true a))))
                      (Err
                        (RegexError 0
                          "pattern too large: 1000003 states (the limit is 10000)")))
                    (Nil)))))))))))

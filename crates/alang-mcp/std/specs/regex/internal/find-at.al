(namespace regex.internal)
(spec find-at : (-> Regex String Int Bool (! [exn] (Option (List Int))))
  (prop empty-iterations
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair p (Pair s want)) (eq (find-at (re p) s 0 false) want))))
          (Cons
            (Pair "(a*?)+"
              (Pair "aa" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
            (Cons
              (Pair "([a-b]|é??)*"
                (Pair "é ba aé "
                  (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
              (Cons
                (Pair "(a*)*"
                  (Pair "b" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
                (Cons
                  (Pair "(|a)+"
                    (Pair "a" (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
                  (Cons
                    (Pair "()*"
                      (Pair "a "
                        (Some (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Nil))))))))
                    (Cons
                      (Pair "(a|b*)+c"
                        (Pair "bbc"
                          (Some (Cons 0 (Cons 3 (Cons 0 (Cons 2 (Nil))))))))
                      (Cons
                        (Pair "(a*)+$"
                          (Pair "ab"
                            (Some (Cons 2 (Cons 2 (Cons 2 (Cons 2 (Nil))))))))
                        (Cons
                          (Pair "(a*)*b"
                            (Pair "aab"
                              (Some (Cons 0 (Cons 3 (Cons 0 (Cons 2 (Nil))))))))
                          (Cons
                            (Pair "(?:(a)|b)*"
                              (Pair "ab"
                                (Some
                                  (Cons 0 (Cons 2 (Cons 0 (Cons 1 (Nil))))))))
                            (Nil))))))))))))))
  (prop examples
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq (find-at (re "a") "aba" 1 false) (Some (Cons 2 (Cons 3 (Nil)))))
          (Cons (eq (find-at (re "a") "aba" 3 false) (None))
            (Cons
              (eq (find-at (re "") "aba" 3 false)
                (Some (Cons 3 (Cons 3 (Nil)))))
              (Cons (eq (find-at (re "") "aba" 4 false) (None))
                (Cons (eq (find-at (re "^a") "aa" 1 true) (None))
                  (Cons
                    (eq (find-at (re "b") "aab" 1 true)
                      (Some (Cons 2 (Cons 3 (Nil)))))
                    (Cons (eq (find-at (re "\\bb") "ab" 1 true) (None))
                      (Cons
                        (eq (find-at (re "\\bb") "éb" 2 false)
                          (Some (Cons 2 (Cons 3 (Nil)))))
                        (Cons
                          (eq (find-at (re "\\bb") "ab" 1 false)
                            (Some (Cons 1 (Cons 2 (Nil)))))
                          (Cons
                            (eq (find-at (re "(a)|b") "xb" 0 false)
                              (Some
                                (Cons 1 (Cons 2 (Cons -1 (Cons -1 (Nil)))))))
                            (Cons
                              (eq (find-at (re "(a)(b)?") "xa" 0 false)
                                (Some
                                  (Cons 1
                                    (Cons 2
                                      (Cons 1
                                        (Cons 2 (Cons -1 (Cons -1 (Nil)))))))))
                              (Nil))))))))))))))))

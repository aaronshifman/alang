(namespace regex.internal)
(spec add : (-> (Tree Inst)
              Int
              Int
              Bool
              Int
              Run
              Int
              (List Int)
              (! [exn div] Run))
  (prop examples
    (fn ()
      (let ((c2 (Cons -1 (Cons -1 (Nil))))
            (c0 (Cons 0 (Cons -1 (Nil))))
            (t (fn (pc a b) (Pair pc (Cons a (Cons b (Nil))))))
            (go
              (fn (p i n pw next pc caps)
                (add (prog-of p) i n pw next (none-of p) pc caps)))
            (seen (fn (p pcs ts) (Run ts (internal.pcs p pcs)))))
        (list.all (fn (x) x)
          (Cons
            (eq (go "a|b" 2 5 false 32 0 c2)
              (seen "a|b"
                (Cons 0 (Cons 1 (Cons 2 (Cons 4 (Nil)))))
                (Cons (t 4 2 -1) (Cons (t 2 2 -1) (Nil)))))
            (Cons
              (eq
                (add (prog-of "a|b")
                  2
                  5
                  false
                  32
                  (Run (Nil) (pcs "a|b" (Cons 4 (Nil))))
                  0
                  c2)
                (seen "a|b"
                  (Cons 0 (Cons 1 (Cons 2 (Cons 4 (Nil)))))
                  (Cons (t 2 2 -1) (Nil))))
              (Cons
                (eq
                  (add (prog-of "a|b")
                    2
                    5
                    false
                    32
                    (Run (Nil) (pcs "a|b" (Cons 0 (Nil))))
                    0
                    c2)
                  (seen "a|b" (Cons 0 (Nil)) (Nil)))
                (Cons
                  (eq (go "a|b" 1 5 false 32 5 c0)
                    (seen "a|b" (Cons 5 (Cons 6 (Nil))) (Cons (t 6 0 1) (Nil))))
                  (Cons
                    (eq (go "(?:a|b*)\\b$" 1 1 false 97 3 c0)
                      (seen "(?:a|b*)\\b$"
                        (Cons 3 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Nil))))))
                        (Cons (t 10 0 1) (Nil))))
                    (Cons
                      (eq (go "(?:a|b*)\\b$" 1 2 false 97 3 c0)
                        (seen "(?:a|b*)\\b$"
                          (Cons 3 (Cons 7 (Cons 8 (Nil))))
                          (Nil)))
                      (Cons
                        (eq (go "(?:a|b*)\\b$" 1 1 true 97 3 c0)
                          (seen "(?:a|b*)\\b$" (Cons 3 (Cons 7 (Nil))) (Nil)))
                        (Cons
                          (eq (go "(?:a|b*)\\b$" 1 2 false 97 4 c0)
                            (seen "(?:a|b*)\\b$"
                              (Cons 4 (Cons 5 (Cons 7 (Cons 8 (Nil)))))
                              (Cons (t 5 0 -1) (Nil))))
                          (Cons
                            (eq (go "(?:a|b*)\\b$" 1 1 false 97 4 c0)
                              (seen "(?:a|b*)\\b$"
                                (Cons 4
                                  (Cons 5
                                    (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Nil)))))))
                                (Cons (t 10 0 1) (Cons (t 5 0 -1) (Nil)))))
                            (Cons
                              (eq (go "(?:$|\\b)" 3 3 false 32 1 c0)
                                (seen "(?:$|\\b)"
                                  (Cons 1
                                    (Cons 2
                                      (Cons 3
                                        (Cons 5 (Cons 6 (Cons 4 (Nil)))))))
                                  (Cons (t 6 0 3) (Nil))))
                              (Cons
                                (eq (go "(?:$|\\b)" 2 3 true 32 1 c0)
                                  (seen "(?:$|\\b)"
                                    (Cons 1
                                      (Cons 2 (Cons 4 (Cons 5 (Cons 6 (Nil))))))
                                    (Cons (t 6 0 2) (Nil))))
                                (Cons
                                  (eq
                                    (go "()|a"
                                      2
                                      5
                                      false
                                      32
                                      1
                                      (Cons 0
                                        (Cons -1 (Cons -1 (Cons -1 (Nil))))))
                                    (seen "()|a"
                                      (Cons 1
                                        (Cons 2
                                          (Cons 3
                                            (Cons 4
                                              (Cons 6
                                                (Cons 7 (Cons 5 (Nil))))))))
                                      (Cons
                                        (Pair 5
                                          (Cons 0
                                            (Cons -1
                                              (Cons -1 (Cons -1 (Nil))))))
                                        (Cons
                                          (Pair 7
                                            (Cons 0
                                              (Cons 2 (Cons 2 (Cons 2 (Nil))))))
                                          (Nil)))))
                                  (Cons
                                    (eq (go "$" 3 3 false -1 0 c2)
                                      (seen "$"
                                        (Cons 0
                                          (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                                        (Cons (t 3 3 3) (Nil))))
                                    (Cons
                                      (eq (go "$" 2 3 false -1 0 c2)
                                        (seen "$"
                                          (Cons 0 (Cons 1 (Nil)))
                                          (Nil)))
                                      (Cons
                                        (eq (go "^" 0 3 false 97 0 c2)
                                          (seen "^"
                                            (Cons 0
                                              (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                                            (Cons (t 3 0 0) (Nil))))
                                        (Cons
                                          (eq (go "^" 1 3 false 97 0 c2)
                                            (seen "^"
                                              (Cons 0 (Cons 1 (Nil)))
                                              (Nil)))
                                          (Cons
                                            (eq
                                              (go "()\\b"
                                                0
                                                3
                                                false
                                                97
                                                0
                                                (Cons -1
                                                  (Cons -1
                                                    (Cons -1 (Cons -1 (Nil))))))
                                              (seen "()\\b"
                                                (Cons 0
                                                  (Cons 1
                                                    (Cons 2
                                                      (Cons 3
                                                        (Cons 4
                                                          (Cons 5 (Nil)))))))
                                                (Cons
                                                  (Pair 5
                                                    (Cons 0
                                                      (Cons 0
                                                        (Cons 0
                                                          (Cons 0 (Nil))))))
                                                  (Nil))))
                                            (Cons
                                              (eq
                                                (go "(?:\\b|x)"
                                                  0
                                                  3
                                                  false
                                                  97
                                                  1
                                                  c0)
                                                (seen "(?:\\b|x)"
                                                  (Cons 1
                                                    (Cons 2
                                                      (Cons 3
                                                        (Cons 5
                                                          (Cons 6
                                                            (Cons 4 (Nil)))))))
                                                  (Cons (t 4 0 -1)
                                                    (Cons (t 6 0 0) (Nil)))))
                                              (Cons
                                                (eq
                                                  (go "^\\b" 0 3 false 97 0 c2)
                                                  (seen "^\\b"
                                                    (Cons 0
                                                      (Cons 1
                                                        (Cons 2
                                                          (Cons 3
                                                            (Cons 4 (Nil))))))
                                                    (Cons (t 4 0 0) (Nil))))
                                                (Nil)))))))))))))))))))))))))

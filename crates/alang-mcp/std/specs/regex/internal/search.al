(namespace regex.internal)
(spec search : (-> (Tree Inst)
                 (Tree Int)
                 (List Int)
                 String
                 Int
                 Bool
                 Int
                 Bool
                 Int
                 Bool
                 Run
                 (Option (List Int))
                 (! [exn div] (Option (List Int))))
  (prop examples
    (fn ()
      (let ((caps (Cons -1 (Cons -1 (Nil))))
            (sp (fn (a b) (Some (Cons a (Cons b (Nil))))))
            (go
              (fn (p s i prev m)
                (match (re p)
                  ((RegexOf _ _ _ prog none anch)
                    (search prog
                      none
                      caps
                      s
                      (string-length s)
                      anch
                      i
                      (word? prev)
                      (at s (string-length s) i)
                      (is-none m)
                      (Run (Nil) none)
                      m)))))
            (big
              (let ((x1 (string-append "xxxxxxxxxxxxxxxx" "xxxxxxxxxxxxxxxx"))
                    (x2 (string-append x1 x1))
                    (x3 (string-append x2 x2))
                    (x4 (string-append x3 x3))
                    (x5 (string-append x4 x4))
                    (x6 (string-append x5 x5))
                    (x7 (string-append x6 x6))
                    (x8 (string-append x7 x7))
                    (x9 (string-append x8 x8))
                    (x10 (string-append x9 x9))
                    (x11 (string-append x10 x10)))
                x11)))
        (list.all (fn (x) x)
          (Cons (eq (go "ab" "xab" 0 -1 (None)) (sp 1 3))
            (Cons (eq (go "ab" "xab" 2 97 (None)) (None))
              (Cons (eq (go "b*" "abb" 1 97 (None)) (sp 1 3))
                (Cons (eq (go "\\b" "ab" 1 97 (None)) (sp 2 2))
                  (Cons (eq (go "\\b" "ab" 1 32 (None)) (sp 1 1))
                    (Cons
                      (eq (go "x" "ab" 0 -1 (Some (Cons 5 (Nil))))
                        (Some (Cons 5 (Nil))))
                      (Cons (eq (go "a+" "baab" 0 -1 (None)) (sp 1 3))
                        (Cons (eq (go "é$" "éé" 0 -1 (None)) (sp 2 4))
                          (Cons (eq (go "$" "ab" 0 -1 (None)) (sp 2 2))
                            (Cons
                              (eq (go "a(?:bc)?" "abd" 0 -1 (None)) (sp 0 1))
                              (Cons (eq (go "a\\b" "ab" 0 -1 (None)) (None))
                                (Cons
                                  (eq (go "a\\b" "a b" 0 -1 (None)) (sp 0 1))
                                  (Cons
                                    (eq
                                      (go "a"
                                        (string-append (text-of 0) "a")
                                        0
                                        -1
                                        (None))
                                      (sp 1 2))
                                    (Cons
                                      (eq (go "\\bb" "ab" 0 -1 (None)) (None))
                                      (Cons
                                        (eq (go "b" "aaab" 0 -1 (None))
                                          (sp 3 4))
                                        (Cons
                                          (eq (go " \\b" " a" 0 -1 (None))
                                            (sp 0 1))
                                          (Cons
                                            (eq (go "\\ba" " a" 0 -1 (None))
                                              (sp 1 2))
                                            (Cons
                                              (eq (go "^a" "aa" 0 -1 (None))
                                                (sp 0 1))
                                              (Cons
                                                (eq (go "^a" "ba" 0 -1 (None))
                                                  (None))
                                                (Cons
                                                  (eq
                                                    (go "^a*" "aab" 0 -1 (None))
                                                    (sp 0 2))
                                                  (Cons
                                                    (eq
                                                      (go "a(?:bcd)?|b"
                                                        "abcb"
                                                        0
                                                        -1
                                                        (None))
                                                      (sp 0 1))
                                                    (Cons
                                                      (eq
                                                        (go "a"
                                                          (string-append "a"
                                                            big)
                                                          0
                                                          -1
                                                          (None))
                                                        (sp 0 1))
                                                      (Cons
                                                        (eq
                                                          (go "^b"
                                                            (string-append "a"
                                                              big)
                                                            0
                                                            -1
                                                            (None))
                                                          (None))
                                                        (Cons
                                                          (eq
                                                            (go "^ab"
                                                              (string-append "a"
                                                                big)
                                                              0
                                                              -1
                                                              (None))
                                                            (None))
                                                          (Nil))))))))))))))))))))))))))))))

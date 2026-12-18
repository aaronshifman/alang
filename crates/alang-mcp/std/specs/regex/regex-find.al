(namespace regex)
(spec regex-find : (-> Regex String (! [exn] (Option Match)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair p (Pair s want)) (eq (span (regex-find (re p) s)) want))))
          (Cons (Pair "b+" (Pair "aabbbc" (Some (Pair 2 5))))
            (Cons (Pair "a|ab" (Pair "ab" (Some (Pair 0 1))))
              (Cons (Pair "ab|a" (Pair "ab" (Some (Pair 0 2))))
                (Cons (Pair "a+?" (Pair "aaa" (Some (Pair 0 1))))
                  (Cons (Pair "a*" (Pair "baa" (Some (Pair 0 0))))
                    (Cons (Pair "x" (Pair "abc" (None)))
                      (Cons (Pair "^b" (Pair "ab" (None)))
                        (Cons (Pair "a$" (Pair "aba" (Some (Pair 2 3))))
                          (Cons
                            (Pair "\\bfoo\\b" (Pair "a foo." (Some (Pair 2 5))))
                            (Cons (Pair "é+" (Pair "aééb" (Some (Pair 1 5))))
                              (Cons (Pair "." (Pair "\né" (Some (Pair 1 3))))
                                (Cons
                                  (Pair "(?i)K[a-c]"
                                    (Pair "xkB" (Some (Pair 1 3))))
                                  (Cons
                                    (Pair "a{2,3}"
                                      (Pair "aaaa" (Some (Pair 0 3))))
                                    (Cons
                                      (Pair "a{2,3}?"
                                        (Pair "aaaa" (Some (Pair 0 2))))
                                      (Cons
                                        (Pair "(a*)*b"
                                          (Pair "aab" (Some (Pair 0 3))))
                                        (Cons (Pair "a[^b]" (Pair "a" (None)))
                                          (Cons
                                            (Pair ""
                                              (Pair "" (Some (Pair 0 0))))
                                            (Cons
                                              (Pair "\\ba"
                                                (Pair "a" (Some (Pair 0 1))))
                                              (Nil)))))))))))))))))))))))
  (prop groups
    (fn ()
      (match (regex-find (re "(?<y>\\d{4})-(\\d\\d)(x)?") "on 2026-12-02")
        ((Some m)
          (list.all (fn (b) b)
            (Cons (eq (match-group 0 m) (Some "2026-12"))
              (Cons (eq (match-group 1 m) (Some "2026"))
                (Cons (eq (match-group 2 m) (Some "12"))
                  (Cons (eq (match-group 3 m) (None))
                    (Cons (eq (match-group 4 m) (None))
                      (Cons (eq (match-named "y" m) (Some "2026"))
                        (Cons (eq (match-named "z" m) (None)) (Nil))))))))))
        ((None) false))))
  (prop linear
    (fn () (eq (regex-find (re "(a|a)*b") (repeat 300 "a")) (None)))))

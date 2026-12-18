(namespace regex.internal)
(spec all : (-> Regex
              String
              Bytes
              Int
              Int
              Bool
              Bool
              (List Match)
              (! [exn div] (List Match)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (map
          (fn (c)
            (match c
              ((Pair p (Pair s (Pair start (Pair adjacent want))))
                (eq
                  (map (fn (m) (Pair (match-start m) (match-end m)))
                    (all (re p)
                      s
                      (string->bytes s)
                      (string-length s)
                      start
                      (word? (prev-scalar s start))
                      adjacent
                      (Nil)))
                  want))))
          (Cons
            (Pair "a*"
              (Pair "baac"
                (Pair 0
                  (Pair false
                    (Cons (Pair 0 0)
                      (Cons (Pair 1 3) (Cons (Pair 4 4) (Nil))))))))
            (Cons
              (Pair "a*"
                (Pair "baac"
                  (Pair 1
                    (Pair true (Cons (Pair 1 3) (Cons (Pair 4 4) (Nil)))))))
              (Cons
                (Pair "a*"
                  (Pair "baac" (Pair 3 (Pair true (Cons (Pair 4 4) (Nil))))))
                (Cons
                  (Pair "a*"
                    (Pair "baac"
                      (Pair 3
                        (Pair false
                          (Cons (Pair 3 3) (Cons (Pair 4 4) (Nil)))))))
                  (Cons (Pair "a*" (Pair "baac" (Pair 4 (Pair true (Nil)))))
                    (Cons
                      (Pair "a*"
                        (Pair "baac"
                          (Pair 4 (Pair false (Cons (Pair 4 4) (Nil))))))
                      (Cons
                        (Pair ""
                          (Pair "éa"
                            (Pair 0
                              (Pair false
                                (Cons (Pair 0 0)
                                  (Cons (Pair 2 2) (Cons (Pair 3 3) (Nil))))))))
                        (Cons
                          (Pair "é|"
                            (Pair "éé"
                              (Pair 0
                                (Pair false
                                  (Cons (Pair 0 2) (Cons (Pair 2 4) (Nil)))))))
                          (Cons
                            (Pair "x*"
                              (Pair "éx"
                                (Pair 0
                                  (Pair false
                                    (Cons (Pair 0 0)
                                      (Cons (Pair 2 3) (Nil)))))))
                            (Cons
                              (Pair "ab"
                                (Pair "abab"
                                  (Pair 0
                                    (Pair false
                                      (Cons (Pair 0 2)
                                        (Cons (Pair 2 4) (Nil)))))))
                              (Cons
                                (Pair "\\b"
                                  (Pair "ab c"
                                    (Pair 0
                                      (Pair false
                                        (Cons (Pair 0 0)
                                          (Cons (Pair 2 2)
                                            (Cons (Pair 3 3)
                                              (Cons (Pair 4 4) (Nil)))))))))
                                (Cons
                                  (Pair "\\b"
                                    (Pair "ab c"
                                      (Pair 1
                                        (Pair false
                                          (Cons (Pair 2 2)
                                            (Cons (Pair 3 3)
                                              (Cons (Pair 4 4) (Nil))))))))
                                  (Cons
                                    (Pair "\\bb|a"
                                      (Pair "ab"
                                        (Pair 0
                                          (Pair false
                                            (Cons (Pair 0 1) (Nil))))))
                                    (Cons
                                      (Pair "é|\\bb"
                                        (Pair "éb"
                                          (Pair 0
                                            (Pair false
                                              (Cons (Pair 0 2)
                                                (Cons (Pair 2 3) (Nil)))))))
                                      (Cons
                                        (Pair "\\bé|b"
                                          (Pair "bé"
                                            (Pair 0
                                              (Pair false
                                                (Cons (Pair 0 1)
                                                  (Cons (Pair 1 3) (Nil)))))))
                                        (Cons
                                          (Pair "x"
                                            (Pair "abc"
                                              (Pair 0 (Pair false (Nil)))))
                                          (Nil)))))))))))))))))))))
  (prop keeps
    (fn ()
      (eq
        (map match-text
          (all (re "b")
            "ab"
            (string->bytes "ab")
            2
            0
            false
            false
            (reverse (regex-find-all (re ".") "xy"))))
        (Cons "x" (Cons "y" (Cons "b" (Nil))))))))

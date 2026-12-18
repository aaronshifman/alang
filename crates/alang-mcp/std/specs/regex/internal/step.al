(namespace regex.internal)
(spec step : (-> (Tree Inst)
               Int
               Int
               Int
               Bool
               Int
               (List (Pair Int (List Int)))
               Run
               (Option (List Int))
               (! [exn] (Pair Run (Option (List Int)))))
  (prop examples
    (fn ()
      (let ((c0 (Cons 0 (Cons -1 (Nil))))
            (c1 (Cons 0 (Cons 1 (Nil))))
            (old (Some (Cons 7 (Nil))))
            (go
              (fn (p n j c cw c2 ts m)
                (step (prog-of p) n j c cw c2 ts (none-of p) m)))
            (seen (fn (p pcs ts) (Run ts (internal.pcs p pcs)))))
        (list.all (fn (x) x)
          (Cons
            (eq
              (go "a$|a\\b"
                1
                1
                97
                true
                -1
                (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil)))
                (None))
              (Pair
                (seen "a$|a\\b"
                  (Cons 3 (Cons 4 (Cons 7 (Cons 8 (Cons 6 (Nil))))))
                  (Cons (Pair 8 c1) (Nil)))
                (None)))
            (Cons
              (eq
                (go "a$|a\\b"
                  2
                  1
                  97
                  true
                  -1
                  (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil)))
                  (None))
                (Pair
                  (seen "a$|a\\b"
                    (Cons 3 (Cons 6 (Cons 7 (Cons 8 (Nil)))))
                    (Cons (Pair 8 c1) (Nil)))
                  (None)))
              (Cons
                (eq
                  (go "a$|a\\b"
                    2
                    1
                    97
                    true
                    98
                    (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil)))
                    (None))
                  (Pair (seen "a$|a\\b" (Cons 3 (Cons 6 (Nil))) (Nil)) (None)))
                (Cons
                  (eq
                    (go "a\\b|a$"
                      1
                      1
                      97
                      true
                      98
                      (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil)))
                      (None))
                    (Pair
                      (seen "a\\b|a$"
                        (Cons 3 (Cons 6 (Cons 7 (Cons 8 (Nil)))))
                        (Cons (Pair 8 c1) (Nil)))
                      (None)))
                  (Cons
                    (eq
                      (go "a\\b|a$"
                        2
                        1
                        97
                        true
                        98
                        (Cons (Pair 2 c0) (Cons (Pair 5 c0) (Nil)))
                        (None))
                      (Pair (seen "a\\b|a$" (Cons 3 (Cons 6 (Nil))) (Nil))
                        (None)))
                    (Cons
                      (eq
                        (go "[^a]"
                          1
                          1
                          0
                          false
                          32
                          (Cons (Pair 1 c0) (Nil))
                          (None))
                        (Pair
                          (seen "[^a]"
                            (Cons 2 (Cons 3 (Nil)))
                            (Cons (Pair 3 c1) (Nil)))
                          (None)))
                      (Cons
                        (eq
                          (go "b|a\\b"
                            5
                            1
                            97
                            true
                            -1
                            (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil)))
                            (None))
                          (Pair
                            (seen "b|a\\b"
                              (Cons 5 (Cons 6 (Cons 7 (Nil))))
                              (Cons (Pair 7 c1) (Nil)))
                            (None)))
                        (Cons
                          (eq
                            (go "b|a\\b"
                              5
                              1
                              97
                              false
                              98
                              (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil)))
                              (None))
                            (Pair
                              (seen "b|a\\b"
                                (Cons 5 (Cons 6 (Cons 7 (Nil))))
                                (Cons (Pair 7 c1) (Nil)))
                              (None)))
                          (Cons
                            (eq
                              (go "b|a$"
                                1
                                1
                                97
                                true
                                98
                                (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil)))
                                (None))
                              (Pair
                                (seen "b|a$"
                                  (Cons 5 (Cons 6 (Cons 7 (Nil))))
                                  (Cons (Pair 7 c1) (Nil)))
                                (None)))
                            (Cons
                              (eq
                                (go "b|a$"
                                  2
                                  1
                                  97
                                  true
                                  98
                                  (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil)))
                                  (None))
                                (Pair (seen "b|a$" (Cons 5 (Nil)) (Nil))
                                  (None)))
                              (Cons
                                (eq
                                  (go "b|a$"
                                    2
                                    1
                                    99
                                    true
                                    98
                                    (Cons (Pair 2 c0) (Cons (Pair 4 c0) (Nil)))
                                    old)
                                  (Pair (none-of "b|a$") old))
                                (Cons
                                  (eq
                                    (go "b|a$"
                                      2
                                      1
                                      98
                                      true
                                      98
                                      (Cons (Pair 7 c0)
                                        (Cons (Pair 2 c0) (Nil)))
                                      old)
                                    (Pair (none-of "b|a$") (Some c0)))
                                  (Cons
                                    (eq
                                      (go "b|a$"
                                        2
                                        1
                                        98
                                        true
                                        98
                                        (Cons (Pair 2 c0)
                                          (Cons (Pair 7 c1)
                                            (Cons (Pair 4 c0) (Nil))))
                                        (None))
                                      (Pair
                                        (seen "b|a$"
                                          (Cons 3 (Cons 6 (Cons 7 (Nil))))
                                          (Cons (Pair 7 c1) (Nil)))
                                        (Some c1)))
                                    (Cons
                                      (eq (go "b|a$" 2 1 98 true 98 (Nil) old)
                                        (Pair (none-of "b|a$") old))
                                      (Cons
                                        (eq
                                          (go "[^a]"
                                            0
                                            0
                                            -1
                                            false
                                            -1
                                            (Cons (Pair 1 c0) (Nil))
                                            (None))
                                          (Pair (none-of "[^a]") (None)))
                                        (Nil)))))))))))))))))))))

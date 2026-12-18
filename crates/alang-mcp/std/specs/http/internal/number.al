(namespace http.internal)
(spec number : (-> Int String Int (! [exn] (Option (Option Int))))
  (prop decimal
    (fn (n k)
      (let ((room (below k 1200)) (s (digits 10 n false)))
        (eq (number 10 s room) (Some (value-model 10 s room))))))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair base (Pair s room)) r) (eq (number base s room) r))))
        (Cons (Pair (Pair 10 (Pair "" 9)) (None))
          (Cons (Pair (Pair 10 (Pair "0" 0)) (Some (Some 0)))
            (Cons (Pair (Pair 10 (Pair "12" 12)) (Some (Some 12)))
              (Cons (Pair (Pair 10 (Pair "13" 12)) (Some (None)))
                (Cons (Pair (Pair 10 (Pair "a" 99)) (None))
                  (Cons (Pair (Pair 16 (Pair "fF" 255)) (Some (Some 255)))
                    (Cons (Pair (Pair 16 (Pair "100" 255)) (Some (None)))
                      (Cons (Pair (Pair 16 (Pair "g" 99)) (None))
                        (Cons (Pair (Pair 16 (Pair "1 2" 99)) (None))
                          (Cons (Pair (Pair 10 (Pair "-1" 99)) (None))
                            (Cons (Pair (Pair 10 (Pair "+1" 99)) (None))
                              (Cons
                                (Pair (Pair 10 (Pair "0009" 9)) (Some (Some 9)))
                                (Cons (Pair (Pair 16 (Pair "/:@G`g" 99)) (None))
                                  (Cons
                                    (Pair
                                      (Pair 10
                                        (Pair "4611686018427387903"
                                          4611686018427387903))
                                      (Some (Some 4611686018427387903)))
                                    (Cons
                                      (Pair
                                        (Pair 10
                                          (Pair "4611686018427387904"
                                            4611686018427387903))
                                        (Some (None)))
                                      (Cons
                                        (Pair
                                          (Pair 10
                                            (Pair "46116860184273879030"
                                              4611686018427387903))
                                          (Some (None)))
                                        (Cons
                                          (Pair
                                            (Pair 16
                                              (Pair "3fffffffffffffff"
                                                4611686018427387903))
                                            (Some (Some 4611686018427387903)))
                                          (Cons
                                            (Pair
                                              (Pair 16
                                                (Pair "4000000000000000"
                                                  4611686018427387903))
                                              (Some (None)))
                                            (Cons
                                              (Pair
                                                (Pair 16
                                                  (Pair "ffffffffffffffffffff"
                                                    4611686018427387903))
                                                (Some (None)))
                                              (Cons
                                                (Pair
                                                  (Pair 16
                                                    (Pair "3fffffffffffffff"
                                                      4611686018427387902))
                                                  (Some (None)))
                                                (Cons
                                                  (Pair
                                                    (Pair 16
                                                      (Pair "8000000000000005"
                                                        4611686018427387903))
                                                    (Some (None)))
                                                  (Cons
                                                    (Pair
                                                      (Pair 10
                                                        (Pair
                                                          "x99999999999999999999"
                                                          5))
                                                      (None))
                                                    (Cons
                                                      (Pair
                                                        (Pair 10
                                                          (Pair
                                                            "99999999999999999999x"
                                                            5))
                                                        (None))
                                                      (Cons
                                                        (Pair
                                                          (Pair 10
                                                            (Pair "20" 19))
                                                          (Some (None)))
                                                        (Cons
                                                          (Pair
                                                            (Pair 10
                                                              (Pair "20" 20))
                                                            (Some (Some 20)))
                                                          (Cons
                                                            (Pair
                                                              (Pair 10
                                                                (Pair "19" 20))
                                                              (Some (Some 19)))
                                                            (Cons
                                                              (Pair
                                                                (Pair 10
                                                                  (Pair "21"
                                                                    20))
                                                                (Some (None)))
                                                              (Nil)))))))))))))))))))))))))))))))
  (prop hex
    (fn (n up k)
      (let ((room (below k 5000)) (s (digits 16 n up)))
        (eq (number 16 s room) (Some (value-model 16 s room))))))
  (prop non-digit
    (fn (n c)
      (let ((s (digits 10 n false)))
        (if (is-some (digit 16 c))
          true
          (eq (number 16 (string-append s (char->string c)) 1000) (None)))))))

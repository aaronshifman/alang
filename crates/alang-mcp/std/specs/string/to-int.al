(namespace string)
(spec to-int : (-> String (! [exn] (Option Int)))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s n) (eq (to-int s) (Some n)))))
        (Cons (Pair "0" 0)
          (Cons (Pair "-0" 0)
            (Cons (Pair "42" 42)
              (Cons (Pair "-17" -17)
                (Cons (Pair "4611686018427387903" int-max)
                  (Cons (Pair "-4611686018427387904" int-min)
                    (Cons (Pair "-4611686018427387900" -4611686018427387900)
                      (Cons (Pair "461168601842738790" 461168601842738790)
                        (Nil))))))))))))
  (prop from-int (fn (n) (eq (to-int (from-int n)) (Some n))))
  (prop non-digit
    (fn (n c)
      (if (is-digit c)
        true
        (eq (to-int (string-append (from-int n) (char->string c))) (None)))))
  (prop rejects
    (fn ()
      (all (fn (s) (eq (to-int s) (None)))
        (Cons ""
          (Cons "-"
            (Cons "1a"
              (Cons "+1"
                (Cons " 1"
                  (Cons "1 "
                    (Cons "--1"
                      (Cons "1-"
                        (Cons "١"
                          (Cons (string-append (from-int int-max) "0")
                            (Cons "4611686018427387904"
                              (Cons "-4611686018427387905"
                                (Cons "-4611686018427387910"
                                  (Cons "-4611686018427387909"
                                    (Cons "46116860184273879030"
                                      (Nil)))))))))))))))))))
  (prop zeros
    (fn (n)
      (let ((k (natural n)))
        (if (eq (to-int (string-append "00" (from-int k))) (Some k))
          (eq (to-int (string-append "-00" (from-int k))) (Some (- 0 k)))
          false)))))

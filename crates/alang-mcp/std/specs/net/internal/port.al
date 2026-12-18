(namespace net.internal)
(spec port : (-> String (! [exn] (Option Int)))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (port s) r))))
        (Cons (Pair "0" (Some 0))
          (Cons (Pair "65535" (Some 65535))
            (Cons (Pair "080" (Some 80))
              (Cons (Pair "65536" (None))
                (Cons (Pair "" (None))
                  (Cons (Pair "-1" (None))
                    (Cons (Pair "+1" (None))
                      (Cons (Pair "-0" (None))
                        (Cons (Pair " 1" (None))
                          (Cons (Pair "99999999999999999999999" (None))
                            (Nil))))))))))))))
  (prop non-digit
    (fn (n c)
      (if (is-digit c)
        true
        (eq (port (string-append (from-int (below n 65536)) (char->string c)))
          (None)))))
  (prop shown
    (fn (n) (let ((p (below n 65536))) (eq (port (from-int p)) (Some p)))))
  (prop too-big
    (fn (n)
      (let ((p (+ 65536 (below n 1000000)))) (eq (port (from-int p)) (None)))))
  (prop zeros
    (fn (n)
      (let ((p (below n 65536)))
        (eq (port (string-append "00" (from-int p))) (Some p))))))

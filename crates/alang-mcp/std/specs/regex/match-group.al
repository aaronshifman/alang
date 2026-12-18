(namespace regex)
(spec match-group : (-> Int Match (! [exn] (Option String)))
  (prop at-zero
    (fn ()
      (match (regex-find (re "(a)(b*)") "ac")
        ((Some m)
          (eq (map (fn (i) (match-group i m)) (Cons 0 (Cons 1 (Cons 2 (Nil)))))
            (Cons (Some "a") (Cons (Some "a") (Cons (Some "") (Nil))))))
        ((None) false))))
  (prop examples
    (fn ()
      (match (regex-find (re "(a)|b") "xb")
        ((Some m)
          (eq
            (map (fn (i) (match-group i m))
              (Cons 0
                (Cons 1
                  (Cons 2
                    (Cons -1
                      (Cons 2305843009213693952
                        (Cons 4611686018427387903
                          (Cons -4611686018427387904 (Nil)))))))))
            (Cons (Some "b")
              (Cons (None)
                (Cons (None)
                  (Cons (None)
                    (Cons (None) (Cons (None) (Cons (None) (Nil))))))))))
        ((None) false))))
  (prop out-of-range
    (fn (i)
      (match (regex-find (re "(a)") "a")
        ((Some m)
          (if (if (>= i 0) (<= i 1) false) true (eq (match-group i m) (None))))
        ((None) false)))))

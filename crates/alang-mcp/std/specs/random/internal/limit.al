(namespace random.internal)
(spec limit : (-> Int (! [exn] Int))
  (prop examples
    (fn ()
      (eq
        (map limit
          (Cons 1
            (Cons 2
              (Cons 3
                (Cons 10
                  (Cons 2305843009213693953
                    (Cons 3458764513820540928
                      (Cons 4611686018427387903 (Nil)))))))))
        (Cons 4611686018427387903
          (Cons 4611686018427387903
            (Cons 4611686018427387902
              (Cons 4611686018427387899
                (Cons 2305843009213693952
                  (Cons 3458764513820540927
                    (Cons 4611686018427387902 (Nil)))))))))))
  (prop multiple
    (fn (k)
      (let ((x (bit-and k 4611686018427387903)))
        (let ((n (if (< x 4611686018427387903) (+ x 1) x)))
          (let ((l (limit n)))
            (if (if (<= 0 (- 4611686018427387903 l))
                  (< (- 4611686018427387903 l) n)
                  false)
              (eq (% (- l (- n 1)) n) 0)
              false)))))))

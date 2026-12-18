(namespace fmt)
(spec fmt-float-fixed : (-> Int Float (! [exn] String))
  (prop clamps
    (fn (d x) (eq (fmt-float-fixed (- 0 (abs d)) x) (fmt-float-fixed 0 x))))
  (prop close
    (fn (d x)
      (let ((f (abs (% d 8))))
        (if (if (is-finite x) (<. (fabs x) 1000000000000.0) false)
          (match (string->float (fmt-float-fixed f x))
            ((Some y)
              (<=. (fabs (-. y x))
                (+. (*. 0.5000001 (tenth f)) (*. 4.0e-16 (fabs x)))))
            ((None) false))
          true))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (fmt-float-fixed 2 3.14159) "3.14")
          (Cons (eq (fmt-float-fixed 2 2.675) "2.68")
            (Cons (eq (fmt-float-fixed 0 2.5) "3")
              (Cons (eq (fmt-float-fixed 0 -2.5) "-3")
                (Cons (eq (fmt-float-fixed 1 -0.04) "-0.0")
                  (Cons (eq (fmt-float-fixed 2 -0.0) "-0.00")
                    (Cons (eq (fmt-float-fixed 2 1.0e-7) "0.00")
                      (Cons
                        (eq (fmt-float-fixed 3 1.0e21)
                          "1000000000000000000000.000")
                        (Cons (eq (fmt-float-fixed 2 99.995) "100.00")
                          (Cons
                            (eq (fmt-float-fixed 20 0.1)
                              "0.10000000000000000000")
                            (Cons (eq (fmt-float-fixed -1 2.5) "3")
                              (Cons
                                (eq (string-length (fmt-float-fixed 101 1.0))
                                  102)
                                (Cons
                                  (eq
                                    (string-length
                                      (fmt-float-fixed 4611686018427387903 1.0))
                                    102)
                                  (Cons
                                    (eq
                                      (fmt-float-fixed -4611686018427387904 1.5)
                                      "2")
                                    (Cons (eq (fmt-float-fixed 2 #nan) "#nan")
                                      (Cons (eq (fmt-float-fixed 2 #inf) "#inf")
                                        (Cons
                                          (eq (fmt-float-fixed 2 #-inf) "#-inf")
                                          (Nil)))))))))))))))))))))
  (prop places
    (fn (d x)
      (let ((f (abs (% d 12))))
        (if (is-finite x)
          (let ((s (fmt-float-fixed f x)))
            (match (string-find "." s)
              ((Some i) (eq (- (string-length s) (+ i 1)) f))
              ((None) (eq f 0))))
          true))))
  (prop sign
    (fn (d x)
      (if (is-finite x)
        (eq (starts-with "-" (fmt-float-fixed (abs (% d 12)) x))
          (starts-with "-" (show x)))
        true))))

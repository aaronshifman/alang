(namespace fmt.internal)
(spec decimal : (-> Float (! [exn] (Pair Bool (Pair (List Int) Int))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (decimal -1.25e-7) (Pair true (Pair (ds "125") -9)))
          (Cons (eq (decimal 2.675) (Pair false (Pair (ds "2675") -3)))
            (Cons (eq (decimal 0.00012) (Pair false (Pair (ds "12") -5)))
              (Cons (eq (decimal 100.0) (Pair false (Pair (ds "1000") -1)))
                (Cons (eq (decimal 1.0e21) (Pair false (Pair (ds "10") 20)))
                  (Cons (eq (decimal 0.0) (Pair false (Pair (Nil) -1)))
                    (Cons (eq (decimal -0.0) (Pair true (Pair (Nil) -1)))
                      (Cons
                        (eq (decimal 5.0e-324)
                          (Pair false (Pair (ds "50") -325)))
                        (Nil))))))))))))
  (prop no-leading-zero
    (fn (x)
      (if (is-finite x)
        (match (decimal x)
          ((Pair _ (Pair ds _))
            (match ds
              ((Nil) (if (<=. x 0.0) (<=. 0.0 x) false))
              ((Cons d _) (not (eq d 0))))))
        true)))
  (prop reads-back
    (fn (x)
      (if (is-finite x)
        (match (decimal x)
          ((Pair neg (Pair ds e))
            (eq
              (string->float
                (string-append (if neg "-" "")
                  (string-append (match ds ((Nil) "0") ((Cons _ _) (text ds)))
                    (string-append "e" (show e)))))
              (Some x))))
        true))))

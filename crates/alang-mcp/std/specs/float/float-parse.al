(namespace float)
(spec float-parse : (-> String (! [exn] (Option Float)))
  (prop padded
    (fn (x)
      (eq (float-parse (string-append " \t" (string-append (show x) "\n")))
        (Some x))))
  (prop plus
    (fn ()
      (if (eq (float-parse "+1.5") (Some 1.5))
        (if (eq (float-parse " +2e3 ") (Some 2000.0))
          (if (eq (float-parse " 7 ") (Some 7.0))
            (eq (float-parse "+-1") (None))
            false)
          false)
        false)))
  (prop rejects
    (fn ()
      (all (fn (s) (eq (float-parse s) (None)))
        (Cons ""
          (Cons "+"
            (Cons "1."
              (Cons "abc"
                (Cons "1 2"
                  (Cons "#nan2" (Cons "+inf" (Cons "++1" (Nil))))))))))))
  (prop saturates
    (fn ()
      (if (eq (float-parse "1e999") (Some #inf))
        (eq (float-parse "1e-400") (Some 0.0))
        false)))
  (prop shows (fn (x) (eq (float-parse (show x)) (Some x))))
  (prop specials
    (fn ()
      (if (eq (float-parse "\t#nan") (Some #nan))
        (if (eq (float-parse " #inf") (Some #inf))
          (if (eq (float-parse "#-inf ") (Some #-inf))
            (eq (float-parse "-inf") (Some #-inf))
            false)
          false)
        false))))

(namespace http.internal)
(spec percent-decode : (-> Bool String (! [exn] String))
  (prop examples
    (fn ()
      (all
        (fn (x)
          (match x ((Pair (Pair plus s) r) (eq (percent-decode plus s) r))))
        (Cons (Pair (Pair true "") "")
          (Cons (Pair (Pair true "a%20b") "a b")
            (Cons (Pair (Pair false "%41%62") "Ab")
              (Cons (Pair (Pair true "%4a%4A") "JJ")
                (Cons (Pair (Pair true "%zz") "%zz")
                  (Cons (Pair (Pair true "%") "%")
                    (Cons (Pair (Pair true "%4") "%4")
                      (Cons (Pair (Pair true "%%41") "%A")
                        (Cons (Pair (Pair true "%C3%A9") "é")
                          (Cons (Pair (Pair true "%e9") "é")
                            (Cons (Pair (Pair true "%FF") "ÿ")
                              (Cons (Pair (Pair true "a+b") "a b")
                                (Cons (Pair (Pair false "a+b") "a+b")
                                  (Cons (Pair (Pair true "%2B+") "+ ")
                                    (Cons (Pair (Pair true "100%") "100%")
                                      (Cons (Pair (Pair true "%G1") "%G1")
                                        (Cons (Pair (Pair true "%1G") "%1G")
                                          (Cons (Pair (Pair true "é%41") "éA")
                                            (Cons
                                              (Pair (Pair true "%2f%2F%7e%00")
                                                (from-chars
                                                  (Cons #\/
                                                    (Cons #\/
                                                      (Cons #\~
                                                        (Cons (int->char 0)
                                                          (Nil)))))))
                                              (Cons
                                                (Pair (Pair false "%2525")
                                                  "%25")
                                                (Cons
                                                  (Pair (Pair true "%C3%A9%FF")
                                                    "Ã©ÿ")
                                                  (Nil)))))))))))))))))))))))))
  (prop model
    (fn (plus ns)
      (let ((ps (map (fn (n) (escape-piece plus n)) ns)))
        (eq
          (percent-decode plus
            (join "" (map (fn (p) (match p ((Pair a _) a))) ps)))
          (join "" (map (fn (p) (match p ((Pair _ b) b))) ps)))))))

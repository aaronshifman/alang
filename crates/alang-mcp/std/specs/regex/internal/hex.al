(namespace regex.internal)
(spec hex : (-> Int (! [exn] String))
  (prop examples
    (fn ()
      (eq
        (map hex
          (Cons 0
            (Cons 1
              (Cons 16
                (Cons 31
                  (Cons 256
                    (Cons 511
                      (Cons 4096
                        (Cons 8191
                          (Cons 65536
                            (Cons 131071
                              (Cons 1048576
                                (Cons 2097151 (Cons 11259375 (Nil)))))))))))))))
        (Cons "000000"
          (Cons "000001"
            (Cons "000010"
              (Cons "00001f"
                (Cons "000100"
                  (Cons "0001ff"
                    (Cons "001000"
                      (Cons "001fff"
                        (Cons "010000"
                          (Cons "01ffff"
                            (Cons "100000"
                              (Cons "1fffff"
                                (Cons "abcdef" (Nil)))))))))))))))))
  (prop reads
    (fn (x)
      (let ((v (gen-scalar x)))
        (eq
          (fold (fn (acc ch) (+ (* acc 16) (hexval (char->int ch))))
            0
            (chars (hex v)))
          v)))))

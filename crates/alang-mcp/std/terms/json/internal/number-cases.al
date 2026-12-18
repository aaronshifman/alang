(namespace json.internal)
(def number-cases : (-> Unit
                      (! [] (List (Pair String (Result Json JsonError)))))
  (fn ()
    (Cons (Pair "0" (Ok (JInt 0)))
      (Cons (Pair "1" (Ok (JInt 1)))
        (Cons (Pair "-0" (Ok (JInt 0)))
          (Cons (Pair "10" (Ok (JInt 10)))
            (Cons (Pair "999999999999999" (Ok (JInt 999999999999999)))
              (Cons (Pair "-999999999999999" (Ok (JInt -999999999999999)))
                (Cons (Pair "1234567890123456" (Ok (JInt 1234567890123456)))
                  (Cons (Pair "9007199254740993" (Ok (JInt 9007199254740993)))
                    (Cons
                      (Pair "4611686018427387903"
                        (Ok (JInt 4611686018427387903)))
                      (Cons
                        (Pair "-4611686018427387904"
                          (Ok (JInt -4611686018427387904)))
                        (Cons
                          (Pair "4611686018427387904"
                            (Ok (JFloat 4.611686018427388e18)))
                          (Cons
                            (Pair "-4611686018427387905"
                              (Ok (JFloat -4.611686018427388e18)))
                            (Cons
                              (Pair "4611686018427387910"
                                (Ok (JFloat 4.611686018427388e18)))
                              (Cons
                                (Pair "-4611686018427387910"
                                  (Ok (JFloat -4.611686018427388e18)))
                                (Cons
                                  (Pair "46116860184273879030"
                                    (Ok (JFloat 4.611686018427388e19)))
                                  (Cons (Pair "-12" (Ok (JInt -12)))
                                    (Cons
                                      (Pair "123456789012345678901234567890"
                                        (Ok (JFloat 1.2345678901234568e29)))
                                      (Cons (Pair "1.0" (Ok (JFloat 1.0)))
                                        (Cons (Pair "-0.0" (Ok (JFloat -0.0)))
                                          (Cons (Pair "0.5" (Ok (JFloat 0.5)))
                                            (Cons
                                              (Pair "1e2" (Ok (JFloat 100.0)))
                                              (Cons
                                                (Pair "1e9"
                                                  (Ok (JFloat 1000000000.0)))
                                                (Cons
                                                  (Pair "1E+2"
                                                    (Ok (JFloat 100.0)))
                                                  (Cons
                                                    (Pair "1E-2"
                                                      (Ok (JFloat 0.01)))
                                                    (Cons
                                                      (Pair "-1.5e-3"
                                                        (Ok (JFloat -0.0015)))
                                                      (Cons
                                                        (Pair "2.5e+0"
                                                          (Ok (JFloat 2.5)))
                                                        (Cons
                                                          (Pair "5e-324"
                                                            (Ok
                                                              (JFloat
                                                                5.0e-324)))
                                                          (Cons
                                                            (Pair "1e-400"
                                                              (Ok (JFloat 0.0)))
                                                            (Cons
                                                              (Pair
                                                                "1e-999999999"
                                                                (Ok
                                                                  (JFloat 0.0)))
                                                              (Cons
                                                                (Pair
                                                                  "0e99999999999999999999"
                                                                  (Ok
                                                                    (JFloat
                                                                      0.0)))
                                                                (Cons
                                                                  (Pair
                                                                    "1.7976931348623157e308"
                                                                    (Ok
                                                                      (JFloat
                                                                        1.7976931348623157e308)))
                                                                  (Cons
                                                                    (Pair
                                                                      "[4611686018427387904,-4611686018427387905,46116860184273879030]"
                                                                      (Ok
                                                                        (JArr
                                                                          (Cons
                                                                            (JFloat
                                                                              4.611686018427388e18)
                                                                            (Cons
                                                                              (JFloat
                                                                                -4.611686018427388e18)
                                                                              (Cons
                                                                                (JFloat
                                                                                  4.611686018427388e19)
                                                                                (Nil)))))))
                                                                    (Cons
                                                                      (Pair
                                                                        "[-1,20,3.25,-4e1]"
                                                                        (Ok
                                                                          (JArr
                                                                            (Cons
                                                                              (JInt
                                                                                -1)
                                                                              (Cons
                                                                                (JInt
                                                                                  20)
                                                                                (Cons
                                                                                  (JFloat
                                                                                    3.25)
                                                                                  (Cons
                                                                                    (JFloat
                                                                                      -40.0)
                                                                                    (Nil))))))))
                                                                      (Nil))))))))))))))))))))))))))))))))))))

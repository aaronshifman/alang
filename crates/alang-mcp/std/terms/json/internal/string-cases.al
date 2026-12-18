(namespace json.internal)
(def string-cases : (-> Unit
                      (! [exn] (List (Pair String (Result Json JsonError)))))
  (fn ()
    (Cons (Pair "\"\"" (Ok (JStr "")))
      (Cons (Pair "\"x\\u00e9\\ud83d\\ude00\\n\"" (Ok (JStr "xé😀\n")))
        (Cons
          (Pair "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\""
            (Ok
              (JStr
                (from-codes
                  (Cons 34
                    (Cons 92
                      (Cons 47
                        (Cons 8
                          (Cons 12 (Cons 10 (Cons 13 (Cons 9 (Nil)))))))))))))
          (Cons (Pair "\"a\\\"b\\\\c\\/d\\\\\\\\\"" (Ok (JStr "a\"b\\c/d\\\\")))
            (Cons (Pair "\"\\nab\\n\"" (Ok (JStr "\nab\n")))
              (Cons
                (Pair
                  "\"ab\\tcd\\rcd\\bcd\\fcd\\ncd\\/cd\\\"cd\\\\cd\\u0041cd\""
                  (Ok
                    (JStr
                      (string-append "ab\tcd\rcd"
                        (string-append (from-codes (Cons 8 (Nil)))
                          (string-append "cd"
                            (string-append (from-codes (Cons 12 (Nil)))
                              "cd\ncd/cd\"cd\\cdAcd")))))))
                (Cons
                  (Pair
                    (string-append "\"" (string-append (repeat 91 "x") "\\n\""))
                    (Ok (JStr (string-append (repeat 91 "x") "\n"))))
                  (Cons
                    (Pair
                      (string-append "\""
                        (string-append (repeat 89 "x") "\\nyy\\n\""))
                      (Ok (JStr (string-append (repeat 89 "x") "\nyy\n"))))
                    (Cons
                      (Pair
                        "\"\\u0041\\u00E9\\u00e9\\u0100\\u2000\\uFFFF\\uabcd\\uABCD\""
                        (Ok
                          (JStr
                            (from-codes
                              (Cons 65
                                (Cons 233
                                  (Cons 233
                                    (Cons 256
                                      (Cons 8192
                                        (Cons 65535
                                          (Cons 43981
                                            (Cons 43981 (Nil)))))))))))))
                      (Cons
                        (Pair "\"\\ud800\\udc00\\udbff\\udfff\\ud7ff\\ue000\""
                          (Ok
                            (JStr
                              (from-codes
                                (Cons 65536
                                  (Cons 1114111
                                    (Cons 55295 (Cons 57344 (Nil)))))))))
                        (Cons
                          (Pair "\"a\\u0000b\\u001F\""
                            (Ok
                              (JStr
                                (from-codes
                                  (Cons 97
                                    (Cons 0 (Cons 98 (Cons 31 (Nil)))))))))
                          (Cons (Pair "\"\\\\u0041\"" (Ok (JStr "\\u0041")))
                            (Cons
                              (Pair
                                (string-append "\"é😀 ]#!"
                                  (string-append
                                    (from-codes (Cons 127 (Cons 8232 (Nil))))
                                    "\""))
                                (Ok
                                  (JStr
                                    (string-append "é😀 ]#!"
                                      (from-codes
                                        (Cons 127 (Cons 8232 (Nil))))))))
                              (Cons
                                (Pair "[\"a\\tb\",\"\",\"\\\"\"]"
                                  (Ok
                                    (JArr
                                      (Cons (JStr "a\tb")
                                        (Cons (JStr "")
                                          (Cons (JStr "\"") (Nil)))))))
                                (Nil)))))))))))))))))

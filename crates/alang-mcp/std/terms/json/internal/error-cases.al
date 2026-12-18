(namespace json.internal)
(def error-cases : (-> Unit
                     (! [exn] (List (Pair String (Result Json JsonError)))))
  (fn ()
    (let ((nul (from-codes (Cons 0 (Nil)))))
      (map
        (fn (p)
          (match p ((Pair d (Pair i why)) (Pair d (Err (JsonError i why))))))
        (Cons (Pair "" (Pair 0 "unexpected end of input"))
          (Cons (Pair " " (Pair 1 "unexpected end of input"))
            (Cons (Pair "[" (Pair 1 "unexpected end of input"))
              (Cons (Pair "[1,]" (Pair 3 "unexpected character"))
                (Cons (Pair "[\"é\",]" (Pair 6 "unexpected character"))
                  (Cons (Pair "{\"a\":}" (Pair 5 "unexpected character"))
                    (Cons (Pair "01" (Pair 1 "trailing characters"))
                      (Cons (Pair "-01" (Pair 2 "trailing characters"))
                        (Cons (Pair "[] x" (Pair 3 "trailing characters"))
                          (Cons (Pair "1." (Pair 2 "bad number"))
                            (Cons (Pair "-" (Pair 0 "bad number"))
                              (Cons (Pair "[-]" (Pair 1 "bad number"))
                                (Cons (Pair "-a" (Pair 0 "bad number"))
                                  (Cons (Pair "-/" (Pair 0 "bad number"))
                                    (Cons (Pair "-:" (Pair 0 "bad number"))
                                      (Cons (Pair "1.e2" (Pair 2 "bad number"))
                                        (Cons
                                          (Pair "[1e]" (Pair 3 "bad number"))
                                          (Cons
                                            (Pair "1e+" (Pair 3 "bad number"))
                                            (Cons
                                              (Pair "1.5E-"
                                                (Pair 5 "bad number"))
                                              (Cons
                                                (Pair "1e/"
                                                  (Pair 2 "bad number"))
                                                (Cons
                                                  (Pair "1e:"
                                                    (Pair 2 "bad number"))
                                                  (Cons
                                                    (Pair "1e400"
                                                      (Pair 0
                                                        "number out of range"))
                                                    (Cons
                                                      (Pair "[-1e400]"
                                                        (Pair 1
                                                          "number out of range"))
                                                      (Cons
                                                        (Pair "1e999999999"
                                                          (Pair 0
                                                            "number out of range"))
                                                        (Cons
                                                          (Pair
                                                            (string-append "1"
                                                              (repeat 400 "0"))
                                                            (Pair 0
                                                              "number out of range"))
                                                          (Cons
                                                            (Pair "\"\\ud83d\""
                                                              (Pair 1
                                                                "lone surrogate"))
                                                            (Cons
                                                              (Pair
                                                                "\"\\ude00\""
                                                                (Pair 1
                                                                  "lone surrogate"))
                                                              (Cons
                                                                (Pair
                                                                  "\"\\udfff\""
                                                                  (Pair 1
                                                                    "lone surrogate"))
                                                                (Cons
                                                                  (Pair
                                                                    "\"\\udc00\""
                                                                    (Pair 1
                                                                      "lone surrogate"))
                                                                  (Cons
                                                                    (Pair
                                                                      "\"\\udc00\\udc00\""
                                                                      (Pair 1
                                                                        "lone surrogate"))
                                                                    (Cons
                                                                      (Pair
                                                                        "\"\\ud83dxudc00\""
                                                                        (Pair 1
                                                                          "lone surrogate"))
                                                                      (Cons
                                                                        (Pair
                                                                          "\"\\ud83d\\Udc00\""
                                                                          (Pair
                                                                            1
                                                                            "lone surrogate"))
                                                                        (Cons
                                                                          (Pair
                                                                            "\"\\ud83dx\""
                                                                            (Pair
                                                                              1
                                                                              "lone surrogate"))
                                                                          (Cons
                                                                            (Pair
                                                                              "\"\\ud83d\\x\""
                                                                              (Pair
                                                                                1
                                                                                "lone surrogate"))
                                                                            (Cons
                                                                              (Pair
                                                                                "\"\\ud83d\\u0041\""
                                                                                (Pair
                                                                                  1
                                                                                  "lone surrogate"))
                                                                              (Cons
                                                                                (Pair
                                                                                  "\"\\ud800\\udbff\""
                                                                                  (Pair
                                                                                    1
                                                                                    "lone surrogate"))
                                                                                (Cons
                                                                                  (Pair
                                                                                    "\"\\ud800\\ue000\""
                                                                                    (Pair
                                                                                      1
                                                                                      "lone surrogate"))
                                                                                  (Cons
                                                                                    (Pair
                                                                                      "\"ab\\ud800\\u12\""
                                                                                      (Pair
                                                                                        3
                                                                                        "lone surrogate"))
                                                                                    (Cons
                                                                                      (Pair
                                                                                        "[1 2]"
                                                                                        (Pair
                                                                                          3
                                                                                          "expected ',' or ']'"))
                                                                                      (Cons
                                                                                        (Pair
                                                                                          "[1"
                                                                                          (Pair
                                                                                            2
                                                                                            "expected ',' or ']'"))
                                                                                        (Cons
                                                                                          (Pair
                                                                                            "{\"a\":1 \"b\":2}"
                                                                                            (Pair
                                                                                              7
                                                                                              "expected ',' or '}'"))
                                                                                          (Cons
                                                                                            (Pair
                                                                                              "{\"a\":1"
                                                                                              (Pair
                                                                                                6
                                                                                                "expected ',' or '}'"))
                                                                                            (Cons
                                                                                              (Pair
                                                                                                "{\"a\" 1}"
                                                                                                (Pair
                                                                                                  5
                                                                                                  "expected ':'"))
                                                                                              (Cons
                                                                                                (Pair
                                                                                                  "{\"a\""
                                                                                                  (Pair
                                                                                                    4
                                                                                                    "expected ':'"))
                                                                                                (Cons
                                                                                                  (Pair
                                                                                                    "{1:2}"
                                                                                                    (Pair
                                                                                                      1
                                                                                                      "expected a string key"))
                                                                                                  (Cons
                                                                                                    (Pair
                                                                                                      "{\"a\":1,}"
                                                                                                      (Pair
                                                                                                        7
                                                                                                        "expected a string key"))
                                                                                                    (Cons
                                                                                                      (Pair
                                                                                                        "{"
                                                                                                        (Pair
                                                                                                          1
                                                                                                          "expected a string key"))
                                                                                                      (Cons
                                                                                                        (Pair
                                                                                                          "\"\t\""
                                                                                                          (Pair
                                                                                                            1
                                                                                                            "control character in string"))
                                                                                                        (Cons
                                                                                                          (Pair
                                                                                                            (string-append
                                                                                                              "\"a"
                                                                                                              (string-append
                                                                                                                nul
                                                                                                                "\""))
                                                                                                            (Pair
                                                                                                              2
                                                                                                              "control character in string"))
                                                                                                          (Cons
                                                                                                            (Pair
                                                                                                              (string-append
                                                                                                                "\""
                                                                                                                (string-append
                                                                                                                  (from-codes
                                                                                                                    (Cons
                                                                                                                      31
                                                                                                                      (Nil)))
                                                                                                                  "\""))
                                                                                                              (Pair
                                                                                                                1
                                                                                                                "control character in string"))
                                                                                                            (Cons
                                                                                                              (Pair
                                                                                                                "\"abc"
                                                                                                                (Pair
                                                                                                                  4
                                                                                                                  "unterminated string"))
                                                                                                              (Cons
                                                                                                                (Pair
                                                                                                                  "{\"a"
                                                                                                                  (Pair
                                                                                                                    3
                                                                                                                    "unterminated string"))
                                                                                                                (Cons
                                                                                                                  (Pair
                                                                                                                    "\"\\x\""
                                                                                                                    (Pair
                                                                                                                      1
                                                                                                                      "bad escape"))
                                                                                                                  (Cons
                                                                                                                    (Pair
                                                                                                                      "\"😀\\x\""
                                                                                                                      (Pair
                                                                                                                        5
                                                                                                                        "bad escape"))
                                                                                                                    (Cons
                                                                                                                      (Pair
                                                                                                                        "\"\\"
                                                                                                                        (Pair
                                                                                                                          1
                                                                                                                          "bad escape"))
                                                                                                                      (Cons
                                                                                                                        (Pair
                                                                                                                          "\"\\u12g4\""
                                                                                                                          (Pair
                                                                                                                            1
                                                                                                                            "bad \\u escape"))
                                                                                                                        (Cons
                                                                                                                          (Pair
                                                                                                                            "\"\\ug234\""
                                                                                                                            (Pair
                                                                                                                              1
                                                                                                                              "bad \\u escape"))
                                                                                                                          (Cons
                                                                                                                            (Pair
                                                                                                                              "\"\\u1g34\""
                                                                                                                              (Pair
                                                                                                                                1
                                                                                                                                "bad \\u escape"))
                                                                                                                            (Cons
                                                                                                                              (Pair
                                                                                                                                "\"\\u123g\""
                                                                                                                                (Pair
                                                                                                                                  1
                                                                                                                                  "bad \\u escape"))
                                                                                                                              (Cons
                                                                                                                                (Pair
                                                                                                                                  "\"\\u12"
                                                                                                                                  (Pair
                                                                                                                                    1
                                                                                                                                    "bad \\u escape"))
                                                                                                                                (Cons
                                                                                                                                  (Pair
                                                                                                                                    "tr"
                                                                                                                                    (Pair
                                                                                                                                      2
                                                                                                                                      "unexpected end of input"))
                                                                                                                                  (Cons
                                                                                                                                    (Pair
                                                                                                                                      "[f"
                                                                                                                                      (Pair
                                                                                                                                        2
                                                                                                                                        "unexpected end of input"))
                                                                                                                                    (Cons
                                                                                                                                      (Pair
                                                                                                                                        "nul"
                                                                                                                                        (Pair
                                                                                                                                          3
                                                                                                                                          "unexpected end of input"))
                                                                                                                                      (Cons
                                                                                                                                        (Pair
                                                                                                                                          "fals"
                                                                                                                                          (Pair
                                                                                                                                            4
                                                                                                                                            "unexpected end of input"))
                                                                                                                                        (Cons
                                                                                                                                          (Pair
                                                                                                                                            "[tru"
                                                                                                                                            (Pair
                                                                                                                                              4
                                                                                                                                              "unexpected end of input"))
                                                                                                                                          (Cons
                                                                                                                                            (Pair
                                                                                                                                              "trué"
                                                                                                                                              (Pair
                                                                                                                                                0
                                                                                                                                                "unexpected character"))
                                                                                                                                            (Cons
                                                                                                                                              (Pair
                                                                                                                                                "[tru]"
                                                                                                                                                (Pair
                                                                                                                                                  1
                                                                                                                                                  "unexpected character"))
                                                                                                                                              (Cons
                                                                                                                                                (Pair
                                                                                                                                                  (string-append
                                                                                                                                                    (from-codes
                                                                                                                                                      (Cons
                                                                                                                                                        65279
                                                                                                                                                        (Nil)))
                                                                                                                                                    "[]")
                                                                                                                                                  (Pair
                                                                                                                                                    0
                                                                                                                                                    "unexpected character"))
                                                                                                                                                (Cons
                                                                                                                                                  (Pair
                                                                                                                                                    "nx"
                                                                                                                                                    (Pair
                                                                                                                                                      0
                                                                                                                                                      "unexpected character"))
                                                                                                                                                  (Cons
                                                                                                                                                    (Pair
                                                                                                                                                      "[tx"
                                                                                                                                                      (Pair
                                                                                                                                                        1
                                                                                                                                                        "unexpected character"))
                                                                                                                                                    (Cons
                                                                                                                                                      (Pair
                                                                                                                                                        "NaN"
                                                                                                                                                        (Pair
                                                                                                                                                          0
                                                                                                                                                          "unexpected character"))
                                                                                                                                                      (Cons
                                                                                                                                                        (Pair
                                                                                                                                                          "Infinity"
                                                                                                                                                          (Pair
                                                                                                                                                            0
                                                                                                                                                            "unexpected character"))
                                                                                                                                                        (Cons
                                                                                                                                                          (Pair
                                                                                                                                                            "+1"
                                                                                                                                                            (Pair
                                                                                                                                                              0
                                                                                                                                                              "unexpected character"))
                                                                                                                                                          (Cons
                                                                                                                                                            (Pair
                                                                                                                                                              ".5"
                                                                                                                                                              (Pair
                                                                                                                                                                0
                                                                                                                                                                "unexpected character"))
                                                                                                                                                            (Cons
                                                                                                                                                              (Pair
                                                                                                                                                                "'a'"
                                                                                                                                                                (Pair
                                                                                                                                                                  0
                                                                                                                                                                  "unexpected character"))
                                                                                                                                                              (Cons
                                                                                                                                                                (Pair
                                                                                                                                                                  "/"
                                                                                                                                                                  (Pair
                                                                                                                                                                    0
                                                                                                                                                                    "unexpected character"))
                                                                                                                                                                (Cons
                                                                                                                                                                  (Pair
                                                                                                                                                                    ":"
                                                                                                                                                                    (Pair
                                                                                                                                                                      0
                                                                                                                                                                      "unexpected character"))
                                                                                                                                                                  (Cons
                                                                                                                                                                    (Pair
                                                                                                                                                                      (string-append
                                                                                                                                                                        "["
                                                                                                                                                                        (string-append
                                                                                                                                                                          nul
                                                                                                                                                                          "]"))
                                                                                                                                                                      (Pair
                                                                                                                                                                        1
                                                                                                                                                                        "unexpected character"))
                                                                                                                                                                    (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

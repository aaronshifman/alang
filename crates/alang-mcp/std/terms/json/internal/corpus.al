(namespace json.internal)
(def corpus : (-> Unit (! [] (List String)))
  (fn ()
    (Cons
      " {\"a\": [1, 2.5, -0, 1e2, true, null, \"x\\u00e9\\ud83d\\ude00\\n\"], \"a\": {}} "
      (Cons "[]"
        (Cons "{}"
          (Cons "[[[]]]"
            (Cons "\"\""
              (Cons "  0  "
                (Cons "{\"\":\"\"}"
                  (Cons "[1e-7,-1.5E3]"
                    (Cons
                      "{\"id\":7,\"name\":\"item 7 é\",\"tags\":[\"a\",\"b\\n\"],\"v\":7.5}"
                      (Nil))))))))))))

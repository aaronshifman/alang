(namespace http.internal)
(spec fault-line : (-> String String String String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (eq (fault-line "GET" "/a" "eval.panic" "boom")
            "500 GET /a: eval.panic: boom")
          (Cons
            (eq (fault-line "POST" "*" "eval.div_by_zero" "")
              "500 POST *: eval.div_by_zero: ")
            (Cons
              (eq (fault-line "GET" "/a" "eval.panic" "a\nb")
                "500 GET /a: eval.panic: a\\x0ab")
              (Cons
                (eq (fault-line "GET" "/a\r" "eval.panic" "\r")
                  "500 GET /a\\x0d: eval.panic: \\x0d")
                (Cons
                  (eq (fault-line "GET" "/" "eval.panic" "a\tb")
                    "500 GET /: eval.panic: a\tb")
                  (Nil))))))))))

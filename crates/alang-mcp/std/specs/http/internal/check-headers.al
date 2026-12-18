(namespace http.internal)
(spec check-headers : (-> (List (Pair String String)) (! [exn] (Option String)))
  (prop clean
    (fn (hs)
      (eq
        (check-headers
          (map (fn (p) (match p ((Pair k v) (Pair (as-token k) (as-value v)))))
            hs))
        (None))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair hs r) (eq (check-headers hs) r))))
        (Cons (Pair (Nil) (None))
          (Cons (Pair (Cons (Pair "X" "a b\té") (Nil)) (None))
            (Cons
              (Pair (Cons (Pair "X" "1") (Cons (Pair "Y Z" "2") (Nil)))
                (Some "a header name is not a token"))
              (Cons
                (Pair (Cons (Pair "X" "a\r\nY: 1") (Nil))
                  (Some "the value of header X holds a control character"))
                (Cons
                  (Pair (Cons (Pair "X" "a\rb") (Nil))
                    (Some "the value of header X holds a control character"))
                  (Cons
                    (Pair (Cons (Pair "X" "a\nb") (Nil))
                      (Some "the value of header X holds a control character"))
                    (Cons
                      (Pair (Cons (Pair "X" (char->string (int->char 0))) (Nil))
                        (Some
                          "the value of header X holds a control character"))
                      (Cons
                        (Pair (Cons (Pair "" "1") (Nil))
                          (Some "a header name is not a token"))
                        (Cons
                          (Pair
                            (Cons (Pair "A" "\r") (Cons (Pair "B C" "1") (Nil)))
                            (Some
                              "the value of header A holds a control character"))
                          (Cons
                            (Pair
                              (Cons (Pair "X" "1") (Cons (Pair "Y" "\n") (Nil)))
                              (Some
                                "the value of header Y holds a control character"))
                            (Cons
                              (Pair
                                (Cons (Pair "X" (char->string (int->char 127)))
                                  (Nil))
                                (Some
                                  "the value of header X holds a control character"))
                              (Cons
                                (Pair
                                  (Cons (Pair "X" (char->string (int->char 27)))
                                    (Nil))
                                  (Some
                                    "the value of header X holds a control character"))
                                (Nil)))))))))))))))))

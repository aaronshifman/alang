(namespace http.internal)
(spec pattern : (-> String (! [exn] (List Seg)))
  (prop examples
    (fn ()
      (let ((bad
              (fn (p why)
                (panic-is
                  (string-append "bad route pattern `"
                    (string-append p (string-append "`: " why)))
                  (catch-fault (fn () (length (pattern p))))))))
        (all (fn (x) x)
          (Cons (eq (pattern "/") (Nil))
            (Cons
              (eq (pattern "/a/:b/*c")
                (Cons (Lit "a") (Cons (Param "b") (Cons (Rest "c") (Nil)))))
              (Cons (eq (pattern "/a/") (Cons (Lit "a") (Cons (Lit "") (Nil))))
                (Cons (eq (pattern "/*r") (Cons (Rest "r") (Nil)))
                  (Cons
                    (eq (pattern "/a%20b/x:y/:é")
                      (Cons (Lit "a b")
                        (Cons (Lit "x:y") (Cons (Param "é") (Nil)))))
                    (Cons
                      (eq (pattern "/caf%C3%A9/a+b%zz/%3Ax")
                        (Cons (Lit "café")
                          (Cons (Lit "a+b%zz") (Cons (Lit ":x") (Nil)))))
                      (Cons (bad "a" "it does not start with /")
                        (Cons (bad "" "it does not start with /")
                          (Cons (bad "/:" "a parameter has no name")
                            (Cons (bad "/a/*" "a parameter has no name")
                              (Cons (bad "/*r/x" "*r is not the last segment")
                                (Cons
                                  (bad "/:a/:a" "two parameters are named a")
                                  (Cons
                                    (bad "/:a/*a" "two parameters are named a")
                                    (Nil))))))))))))))))))
  (prop literals
    (fn (ws)
      (let ((xs (map word ws)))
        (eq (pattern (string-append "/" (join "/" xs)))
          (map (fn (x) (Lit x)) xs))))))

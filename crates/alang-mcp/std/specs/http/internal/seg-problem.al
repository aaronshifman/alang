(namespace http.internal)
(spec seg-problem : (-> (List Seg) (! [exn] (Option String)))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair segs r) (eq (seg-problem segs) r))))
        (Cons (Pair (Nil) (None))
          (Cons
            (Pair (Cons (Lit "") (Cons (Param "a") (Cons (Rest "b") (Nil))))
              (None))
            (Cons
              (Pair (Cons (Param "") (Nil)) (Some "a parameter has no name"))
              (Cons
                (Pair (Cons (Lit "a") (Cons (Rest "") (Nil)))
                  (Some "a parameter has no name"))
                (Cons
                  (Pair (Cons (Rest "r") (Cons (Lit "x") (Nil)))
                    (Some "*r is not the last segment"))
                  (Cons
                    (Pair
                      (Cons (Param "") (Cons (Rest "r") (Cons (Lit "x") (Nil))))
                      (Some "a parameter has no name"))
                    (Cons
                      (Pair
                        (Cons (Lit "x")
                          (Cons (Rest "r") (Cons (Rest "s") (Nil))))
                        (Some "*r is not the last segment"))
                      (Cons
                        (Pair (Cons (Rest "a") (Cons (Param "a") (Nil)))
                          (Some "*a is not the last segment"))
                        (Cons
                          (Pair (Cons (Param "a") (Cons (Param "a") (Nil)))
                            (Some "two parameters are named a"))
                          (Cons
                            (Pair
                              (Cons (Param "b")
                                (Cons (Param "a") (Cons (Rest "a") (Nil))))
                              (Some "two parameters are named a"))
                            (Cons
                              (Pair (Cons (Param "a") (Cons (Lit "a") (Nil)))
                                (None))
                              (Cons
                                (Pair (Cons (Lit "a") (Cons (Lit "a") (Nil)))
                                  (None))
                                (Nil)))))))))))))))))

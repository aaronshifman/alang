(namespace http.internal)
(spec route-key : (-> (List Seg)
                    (List String)
                    (! [exn]
                      (Option (Pair (List Int) (List (Pair String String))))))
  (prop examples
    (fn ()
      (all
        (fn (x)
          (match x
            ((Pair (Pair p s) r) (eq (route-key (pattern p) (segments s)) r))))
        (Cons (Pair (Pair "/" "/") (Some (Pair (Cons 1 (Nil)) (Nil))))
          (Cons (Pair (Pair "/" "/a") (None))
            (Cons (Pair (Pair "/a" "/") (None))
              (Cons (Pair (Pair "/:a" "/") (None))
                (Cons
                  (Pair (Pair "/a/b" "/a/b")
                    (Some (Pair (Cons 3 (Cons 3 (Cons 1 (Nil)))) (Nil))))
                  (Cons (Pair (Pair "/a/b" "/a/c") (None))
                    (Cons (Pair (Pair "/a/b" "/a") (None))
                      (Cons (Pair (Pair "/a" "/a/b") (None))
                        (Cons
                          (Pair (Pair "/a/:x/:y" "/a/b/c")
                            (Some
                              (Pair (Cons 3 (Cons 2 (Cons 2 (Cons 1 (Nil)))))
                                (Cons (Pair "x" "b")
                                  (Cons (Pair "y" "c") (Nil))))))
                          (Cons
                            (Pair (Pair "/a/*r" "/a")
                              (Some
                                (Pair (Cons 3 (Cons 0 (Nil)))
                                  (Cons (Pair "r" "") (Nil)))))
                            (Cons
                              (Pair (Pair "/a/*r" "/a/b/c")
                                (Some
                                  (Pair
                                    (Cons 3 (Cons 1 (Cons 1 (Cons 0 (Nil)))))
                                    (Cons (Pair "r" "b/c") (Nil)))))
                              (Cons
                                (Pair (Pair "/:p/*r" "/x/")
                                  (Some
                                    (Pair (Cons 2 (Cons 1 (Cons 0 (Nil))))
                                      (Cons (Pair "p" "x")
                                        (Cons (Pair "r" "") (Nil))))))
                                (Cons
                                  (Pair (Pair "/*r" "/")
                                    (Some
                                      (Pair (Cons 0 (Nil))
                                        (Cons (Pair "r" "") (Nil)))))
                                  (Cons
                                    (Pair (Pair "/a/" "/a/")
                                      (Some
                                        (Pair (Cons 3 (Cons 3 (Cons 1 (Nil))))
                                          (Nil))))
                                    (Cons (Pair (Pair "/a/" "/a") (None))
                                      (Cons (Pair (Pair "/:x" "/a/") (None))
                                        (Nil))))))))))))))))))))
  (prop lengths
    (fn (ps ss)
      (let ((segs
              (map
                (fn (p)
                  (match p
                    ((Pair k w)
                      (let ((x (word w)))
                        (if (eq (below k 3) 0) (Lit x) (Param x))))))
                ps))
            (path (map word ss)))
        (all
          (fn (pat)
            (match (route-key pat path)
              ((Some (Pair k _)) (eq (length k) (+ (length path) 1)))
              ((None) true)))
          (Cons segs
            (Cons (append segs (Cons (Rest "r") (Nil)))
              (Cons (map (fn (s) (Param s)) path)
                (Cons (map (fn (x) (Lit x)) path) (Nil))))))))))

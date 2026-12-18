(namespace http.internal)
(spec rel-under : (-> String String (! [exn] (Option String)))
  (prop children
    (fn (ws)
      (let ((xs (map word ws)))
        (eq (rel-under "/r" (join "/" (Cons "/r" xs))) (Some (join "/" xs))))))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair (Pair r t) s) (eq (rel-under r t) s))))
        (Cons (Pair (Pair "/a" "/a/b") (Some "b"))
          (Cons (Pair (Pair "/a" "/ab") (None))
            (Cons (Pair (Pair "/a" "/a") (Some ""))
              (Cons (Pair (Pair "/" "/") (Some ""))
                (Cons (Pair (Pair "/" "/a/b") (Some "a/b"))
                  (Cons (Pair (Pair "/a/b" "/a") (None))
                    (Cons (Pair (Pair "/a" "/b/a") (None))
                      (Cons (Pair (Pair "/a" "/") (None))
                        (Cons (Pair (Pair "/a/b" "/a/bc/d") (None))
                          (Cons (Pair (Pair "/a/" "/a/b") (Some "b"))
                            (Cons (Pair (Pair "/a/" "/b") (None))
                              (Cons (Pair (Pair "/" "a") (None))
                                (Cons
                                  (Pair
                                    (Pair "/h/.local/site"
                                      "/h/.local/site/a.txt")
                                    (Some "a.txt"))
                                  (Cons
                                    (Pair (Pair "/a" "/a/.env") (Some ".env"))
                                    (Nil))))))))))))))))))
  (prop siblings
    (fn (w) (eq (rel-under "/r" (string-append "/r" (word w))) (None)))))

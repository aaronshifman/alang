(namespace http.internal)
(spec with-authority : (-> String
                         (List (Pair String String))
                         (! [exn] (List (Pair String String))))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair hs r) (eq (with-authority "a:8" hs) r))))
        (Cons (Pair (Nil) (Cons (Pair "Host" "a:8") (Nil)))
          (Cons
            (Pair (Cons (Pair "X" "1") (Nil))
              (Cons (Pair "X" "1") (Cons (Pair "Host" "a:8") (Nil))))
            (Cons
              (Pair
                (Cons (Pair "X" "1")
                  (Cons (Pair "hOsT" "o") (Cons (Pair "Y" "2") (Nil))))
                (Cons (Pair "X" "1")
                  (Cons (Pair "hOsT" "a:8") (Cons (Pair "Y" "2") (Nil)))))
              (Cons
                (Pair (Cons (Pair "Host" "o") (Cons (Pair "host" "p, q") (Nil)))
                  (Cons (Pair "Host" "a:8") (Cons (Pair "host" "a:8") (Nil))))
                (Cons
                  (Pair (Cons (Pair "Host" "") (Nil))
                    (Cons (Pair "Host" "a:8") (Nil)))
                  (Cons
                    (Pair
                      (Cons (Pair "Host" "")
                        (Cons (Pair "X" "1") (Cons (Pair "HOST" "o") (Nil))))
                      (Cons (Pair "Host" "a:8")
                        (Cons (Pair "X" "1") (Cons (Pair "HOST" "a:8") (Nil)))))
                    (Cons
                      (Pair
                        (Cons (Pair "Hosts" "o") (Cons (Pair "hos" "o") (Nil)))
                        (Cons (Pair "Hosts" "o")
                          (Cons (Pair "hos" "o")
                            (Cons (Pair "Host" "a:8") (Nil)))))
                      (Nil))))))))))))

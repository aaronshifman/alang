(namespace http.internal)
(spec connection-has : (-> (List (Pair String String)) String (! [exn] Bool))
  (prop examples
    (fn ()
      (all
        (fn (p) (match p ((Pair (Pair hs t) r) (eq (connection-has hs t) r))))
        (Cons (Pair (Pair (Nil) "close") false)
          (Cons
            (Pair (Pair (Cons (Pair "Connection" "close") (Nil)) "close") true)
            (Cons
              (Pair
                (Pair (Cons (Pair "connection" "keep-alive, CLOSE") (Nil))
                  "close")
                true)
              (Cons
                (Pair
                  (Pair (Cons (Pair "connection" "keep-alive, CLOSE") (Nil))
                    "keep-alive")
                  true)
                (Cons
                  (Pair
                    (Pair (Cons (Pair "Connection" "Keep-Alive") (Nil))
                      "keep-alive")
                    true)
                  (Cons
                    (Pair
                      (Pair (Cons (Pair "Connection" "closed") (Nil)) "close")
                      false)
                    (Cons
                      (Pair (Pair (Cons (Pair "X" "close") (Nil)) "close")
                        false)
                      (Cons
                        (Pair
                          (Pair
                            (Cons (Pair "Connection" "upgrade")
                              (Cons (Pair "CONNECTION" " close ") (Nil)))
                            "close")
                          true)
                        (Nil)))))))))))))

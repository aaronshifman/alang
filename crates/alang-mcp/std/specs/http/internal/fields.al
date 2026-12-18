(namespace http.internal)
(spec fields : (-> (List (Pair String String)) String (! [exn] (List String)))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair hs n) r) (eq (fields hs n) r))))
        (Cons (Pair (Pair (Nil) "te") (Nil))
          (Cons
            (Pair
              (Pair
                (Cons (Pair "TE" " a , b")
                  (Cons (Pair "tx" "c")
                    (Cons (Pair "t" "d") (Cons (Pair "te" "") (Nil)))))
                "te")
              (Cons "a" (Cons "b" (Cons "" (Nil)))))
            (Cons
              (Pair
                (Pair
                  (Cons (Pair "Content-Lengtx" "1")
                    (Cons (Pair "content-length" "2") (Nil)))
                  "content-length")
                (Cons "2" (Nil)))
              (Nil))))))))

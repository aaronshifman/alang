(namespace http.internal)
(spec ows-start : (-> Int Int Bytes (! [exn] Int))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair i e) r) (eq (ows-start i e #x"20612009622020") r))))
        (Cons (Pair (Pair 0 7) 1)
          (Cons (Pair (Pair 1 7) 1)
            (Cons (Pair (Pair 2 7) 4)
              (Cons (Pair (Pair 2 3) 3)
                (Cons (Pair (Pair 2 2) 2)
                  (Cons (Pair (Pair 5 7) 7)
                    (Cons (Pair (Pair 0 0) 0)
                      (Cons (Pair (Pair 7 7) 7) (Nil)))))))))))))

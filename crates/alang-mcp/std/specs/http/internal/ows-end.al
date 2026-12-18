(namespace http.internal)
(spec ows-end : (-> Int Int Bytes (! [exn] Int))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair i e) r) (eq (ows-end i e #x"20612009622020") r))))
        (Cons (Pair (Pair 0 7) 5)
          (Cons (Pair (Pair 0 5) 5)
            (Cons (Pair (Pair 0 4) 2)
              (Cons (Pair (Pair 3 4) 3)
                (Cons (Pair (Pair 1 1) 1)
                  (Cons (Pair (Pair 0 1) 0)
                    (Cons (Pair (Pair 0 0) 0)
                      (Cons (Pair (Pair 6 7) 6) (Nil)))))))))))))

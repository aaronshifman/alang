(namespace http.internal)
(spec push-piece : (-> Int
                     Bytes
                     (List (Pair Int Bytes))
                     (! [] (List (Pair Int Bytes))))
  (prop joins
    (fn (bs)
      (eq (stack-bytes (fold (fn (st b) (push-piece 0 b st)) (Nil) bs))
        (fold bytes-append #x"" bs))))
  (prop level
    (fn ()
      (eq
        (push-piece 1
          #x"02"
          (Cons (Pair 1 #x"01") (Cons (Pair 3 #x"00") (Nil))))
        (Cons (Pair 2 #x"0102") (Cons (Pair 3 #x"00") (Nil))))))
  (prop shapes
    (fn ()
      (let ((push (fn (st b) (push-piece 0 b st))))
        (all (fn (p) (match p ((Pair bs r) (eq (fold push (Nil) bs) r))))
          (Cons (Pair (Nil) (Nil))
            (Cons (Pair (Cons #x"01" (Nil)) (Cons (Pair 0 #x"01") (Nil)))
              (Cons
                (Pair (Cons #x"01" (Cons #x"02" (Nil)))
                  (Cons (Pair 1 #x"0102") (Nil)))
                (Cons
                  (Pair (Cons #x"01" (Cons #x"02" (Cons #x"03" (Nil))))
                    (Cons (Pair 0 #x"03") (Cons (Pair 1 #x"0102") (Nil))))
                  (Cons
                    (Pair
                      (Cons #x"01"
                        (Cons #x"02" (Cons #x"03" (Cons #x"04" (Nil)))))
                      (Cons (Pair 2 #x"01020304") (Nil)))
                    (Cons
                      (Pair
                        (Cons #x"01"
                          (Cons #x"02"
                            (Cons #x"03"
                              (Cons #x"04" (Cons #x"05" (Cons #x"06" (Nil)))))))
                        (Cons (Pair 1 #x"0506")
                          (Cons (Pair 2 #x"01020304") (Nil))))
                      (Nil))))))))))))

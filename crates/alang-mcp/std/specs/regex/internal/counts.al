(namespace regex.internal)
(spec counts : (-> (List (Pair Int Int))
                 (! [] (Option (Pair (Pair Int Int) (List (Pair Int Int))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (counts (scalars "2}x"))
            (Some (Pair (Pair 2 2) (tail-of "2}x" 2))))
          (Cons
            (eq (counts (scalars "2,}x"))
              (Some (Pair (Pair 2 -1) (tail-of "2,}x" 3))))
            (Cons
              (eq (counts (scalars "2,15}x"))
                (Some (Pair (Pair 2 15) (tail-of "2,15}x" 5))))
              (Cons (eq (counts (scalars "2")) (None))
                (Cons (eq (counts (scalars "2,")) (None))
                  (Cons (eq (counts (scalars "2,5")) (None))
                    (Cons (eq (counts (scalars "2,5x")) (None))
                      (Cons (eq (counts (scalars ",5}")) (None))
                        (Cons (eq (counts (scalars "2x}")) (None))
                          (Cons (eq (counts (scalars "2,x}")) (None))
                            (Cons (eq (counts (Nil)) (None))
                              (Nil))))))))))))))))

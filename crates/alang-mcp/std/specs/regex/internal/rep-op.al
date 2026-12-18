(namespace regex.internal)
(spec rep-op : (-> (List (Pair Int Int))
                 (! []
                   (Option
                     (Pair Int (Pair (Pair Int Int) (List (Pair Int Int)))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (rep-op (tail-of "é*x" 1))
            (Some (Pair 2 (Pair (Pair 0 -1) (tail-of "é*x" 2)))))
          (Cons
            (eq (rep-op (tail-of "é+x" 1))
              (Some (Pair 2 (Pair (Pair 1 -1) (tail-of "é+x" 2)))))
            (Cons
              (eq (rep-op (tail-of "é?x" 1))
                (Some (Pair 2 (Pair (Pair 0 1) (tail-of "é?x" 2)))))
              (Cons
                (eq (rep-op (tail-of "é{3,4}x" 1))
                  (Some (Pair 2 (Pair (Pair 3 4) (tail-of "é{3,4}x" 6)))))
                (Cons (eq (rep-op (scalars "{x")) (None))
                  (Cons (eq (rep-op (scalars "x2}")) (None))
                    (Cons (eq (rep-op (Nil)) (None)) (Nil))))))))))))

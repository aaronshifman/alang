(namespace map.internal)
(def shapes
  (fn ()
    (Cons (Pair (Cons 1 (Cons 2 (Nil))) (Cons 1 (Cons 2 (Nil))))
      (Cons (Pair (Cons 9 (Cons 8 (Nil))) (Cons 9 (Cons 8 (Nil))))
        (Cons
          (Pair (Cons 2 (Cons 1 (Cons 3 (Cons 4 (Cons 5 (Nil))))))
            (Cons 2 (Cons 1 (Cons 4 (Cons 3 (Cons 5 (Nil)))))))
          (Cons
            (Pair (Cons 8 (Cons 9 (Cons 7 (Cons 6 (Cons 5 (Nil))))))
              (Cons 8 (Cons 6 (Cons 5 (Cons 7 (Cons 9 (Nil)))))))
            (Cons
              (Pair (Cons 2 (Cons 1 (Cons 6 (Cons 7 (Cons 4 (Cons 5 (Nil)))))))
                (Cons 4 (Cons 2 (Cons 1 (Cons 6 (Cons 5 (Cons 7 (Nil))))))))
              (Cons
                (Pair
                  (Cons 8 (Cons 9 (Cons 4 (Cons 3 (Cons 6 (Cons 5 (Nil)))))))
                  (Cons 6 (Cons 4 (Cons 3 (Cons 5 (Cons 8 (Cons 9 (Nil))))))))
                (Cons
                  (Pair
                    (Cons 2 (Cons 1 (Cons 4 (Cons 3 (Cons 5 (Cons -1 (Nil)))))))
                    (Cons 4 (Cons 2 (Cons 3 (Cons 5 (Nil))))))
                  (Cons
                    (Pair
                      (Cons 8
                        (Cons 9 (Cons 6 (Cons 7 (Cons 5 (Cons -9 (Nil)))))))
                      (Cons 6 (Cons 5 (Cons 8 (Cons 7 (Nil))))))
                    (Nil)))))))))))

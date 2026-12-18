(namespace http.internal)
(spec put-idle : (forall (c)
                   (-> (List (Pair String c))
                     String
                     c
                     Int
                     (! [] (Pair (List (Pair String c)) (Option c)))))
  (prop examples
    (fn ()
      (all
        (fn (p) (match p ((Pair (Pair xs n) r) (eq (put-idle xs "a" 9 n) r))))
        (Cons (Pair (Pair (Nil) 1) (Pair (Cons (Pair "a" 9) (Nil)) (None)))
          (Cons (Pair (Pair (Nil) 0) (Pair (Nil) (Some 9)))
            (Cons (Pair (Pair (Nil) -1) (Pair (Nil) (Some 9)))
              (Cons
                (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) 1)
                  (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) (Some 9)))
                (Cons
                  (Pair (Pair (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))) 2)
                    (Pair
                      (Cons (Pair "a" 9)
                        (Cons (Pair "a" 1) (Cons (Pair "b" 2) (Nil))))
                      (None)))
                  (Cons
                    (Pair (Pair (Cons (Pair "b" 1) (Cons (Pair "b" 2) (Nil))) 1)
                      (Pair
                        (Cons (Pair "a" 9)
                          (Cons (Pair "b" 1) (Cons (Pair "b" 2) (Nil))))
                        (None)))
                    (Nil))))))))))
  (prop model
    (fn (xs k v n)
      (let ((m (below n 4))
            (have
              (length (filter (fn (p) (match p ((Pair j _) (eq j k)))) xs))))
        (eq (put-idle xs k v m)
          (if (< have m)
            (Pair (Cons (Pair k v) xs) (None))
            (Pair xs (Some v))))))))

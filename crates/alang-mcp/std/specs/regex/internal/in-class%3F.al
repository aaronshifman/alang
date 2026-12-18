(namespace regex.internal)
(spec in-class? : (-> Bool (List (Pair Int Int)) Int (! [] Bool))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (in-class? false (Cons (Pair 5 7) (Nil)) 5)
          (Cons (in-class? false (Cons (Pair 5 7) (Nil)) 7)
            (Cons (not (in-class? false (Cons (Pair 5 7) (Nil)) 4))
              (Cons (not (in-class? false (Cons (Pair 5 7) (Nil)) 8))
                (Cons
                  (in-class? false (Cons (Pair 1 2) (Cons (Pair 5 7) (Nil))) 6)
                  (Cons (not (in-class? false (Nil) 0))
                    (Cons (in-class? true (Nil) 0)
                      (Cons (not (in-class? true (Cons (Pair 5 7) (Nil)) 6))
                        (Nil))))))))))))
  (prop negates
    (fn (xs c)
      (let ((rs (gen-ranges xs)))
        (eq (in-class? true rs c) (not (in-class? false rs c)))))))

(namespace regex.internal)
(spec pairs : (-> (List Int) (! [] (List (Option (Pair Int Int)))))
  (prop examples
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq
            (pairs
              (Cons 0
                (Cons 2
                  (Cons -1
                    (Cons -1 (Cons -1 (Cons 4 (Cons 3 (Cons -1 (Nil))))))))))
            (Cons (Some (Pair 0 2))
              (Cons (None) (Cons (None) (Cons (Some (Pair 3 -1)) (Nil))))))
          (Cons (eq (pairs (Cons 1 (Nil))) (Nil))
            (Cons (eq (pairs (Nil)) (Nil)) (Nil))))))))

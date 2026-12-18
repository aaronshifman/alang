(namespace regex.internal)
(spec holds : (-> Int Int Int Bool Int (! [] Bool))
  (prop examples
    (fn ()
      (eq
        (map
          (fn (c)
            (match c ((Pair k (Pair i (Pair pw next))) (holds k i 3 pw next))))
          (Cons (Pair 0 (Pair 0 (Pair false 32)))
            (Cons (Pair 0 (Pair 1 (Pair true 97)))
              (Cons (Pair 1 (Pair 3 (Pair false 32)))
                (Cons (Pair 1 (Pair 2 (Pair true -1)))
                  (Cons (Pair 2 (Pair 1 (Pair true 32)))
                    (Cons (Pair 2 (Pair 1 (Pair false 97)))
                      (Cons (Pair 2 (Pair 3 (Pair true -1)))
                        (Cons (Pair 2 (Pair 1 (Pair true 98)))
                          (Cons (Pair 2 (Pair 1 (Pair false 32)))
                            (Cons (Pair 2 (Pair 0 (Pair false -1)))
                              (Nil))))))))))))
        (Cons true
          (Cons false
            (Cons true
              (Cons false
                (Cons true
                  (Cons true
                    (Cons true
                      (Cons false (Cons false (Cons false (Nil)))))))))))))))

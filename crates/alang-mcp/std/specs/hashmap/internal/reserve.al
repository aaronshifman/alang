(namespace hashmap.internal)
(spec reserve : (forall (k v)
                  (-> (HashTable k v) (! [st exn div] (HashTable k v))))
  (prop examples
    (fn ()
      (let ((r
              (fn (l g b want)
                (reserved (reserve (claiming l g b)) l g b want))))
        (all (fn (b) b)
          (Cons (r 5 0 3 -1)
            (Cons (r 6 0 3 4)
              (Cons (r 2 3 3 -1)
                (Cons (r 2 4 3 3)
                  (Cons (r 3 3 3 3)
                    (Cons (r 4 2 3 4)
                      (Cons (r 11 0 4 -1)
                        (Cons (r 12 0 4 5)
                          (Cons (r 7 5 4 4)
                            (Cons (r 8 4 4 5)
                              (Cons (r 0 5 3 -1)
                                (Cons (r 0 6 3 3) (Nil)))))))))))))))))
  (prop policy
    (fn (x y z)
      (let ((live (abs (% x 40)))
            (gone (abs (% y 40)))
            (bits (+ 3 (abs (% z 3)))))
        (reserved (reserve (claiming live gone bits))
          live
          gone
          bits
          (if (<= (* 4 (+ live (+ gone 1))) (* 3 (shift-left bits 1)))
            -1
            (if (> (* 2 (+ live 1)) (shift-left bits 1)) (+ bits 1) bits)))))))

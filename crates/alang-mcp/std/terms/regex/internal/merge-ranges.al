(namespace regex.internal)
(def merge-ranges : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (fn (rs)
    (reverse
      (fold
        (fn (acc p)
          (match p
            ((Pair c d)
              (match acc
                ((Cons (Pair a b) r)
                  (if (<= c (+ b 1)) (Cons (Pair a (max d b)) r) (Cons p acc)))
                ((Nil) (Cons p acc))))))
        (Nil)
        rs))))

(namespace array.internal)
(def fold-from : (forall (a b e)
                   (-> (-> b a (! e b))
                     b
                     (Array a)
                     Int
                     Int
                     (! [st exn div | e] b)))
  (fn (f acc s i n)
    (if (>= i n) acc (fold-from f (f acc (array-get i s)) s (+ i 1) n))))

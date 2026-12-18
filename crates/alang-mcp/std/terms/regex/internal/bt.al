(namespace regex.internal)
(def bt : (-> String
            Int
            Ast
            Int
            Int
            (List Int)
            (-> Int Int (List Int) (! [exn div] (Pair Int (Option (List Int)))))
            (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s n a fuel i caps k)
    (if (<= fuel 0)
      (Pair -1 (None))
      (let ((f (- fuel 1)))
        (match a
          ((AEmpty) (k f i caps))
          ((AClass neg rs)
            (let ((c (at s n i)))
              (if (if (>= c 0) (in-class? neg rs c) false)
                (k f (+ i (width c)) caps)
                (Pair f (None)))))
          ((AAssert t)
            (if (holds t i n (word? (prev-scalar s i)) (at s n i))
              (k f i caps)
              (Pair f (None))))
          ((ACat xs)
            (match xs
              ((Nil) (k f i caps))
              ((Cons x r)
                (bt s
                  n
                  x
                  f
                  i
                  caps
                  (fn (f2 j cs) (bt s n (ACat r) f2 j cs k))))))
          ((AAlt xs)
            (match xs
              ((Nil) (Pair f (None)))
              ((Cons x r)
                (match (bt s n x f i caps k)
                  ((Pair f2 (None)) (bt s n (AAlt r) f2 i caps k))
                  (found found)))))
          ((AGroup g x)
            (bt s
              n
              x
              f
              i
              (set-slot (* 2 g) i caps)
              (fn (f2 j cs) (k f2 j (set-slot (+ 1 (* 2 g)) j cs)))))
          ((ARep lo hi greedy x) (bt-rep s n lo hi greedy x f i caps k)))))))

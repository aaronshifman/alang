(namespace regex.internal)
(spec next-is? : (-> Int (List (Pair Int Int)) (! [] Bool))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (next-is? 97 (scalars "ab"))
          (Cons (not (next-is? 98 (scalars "ab")))
            (Cons (not (next-is? 97 (Nil))) (Nil))))))))

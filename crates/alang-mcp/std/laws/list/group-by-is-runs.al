(namespace list)
(law group-by-is-runs
  (fn (xs)
    (is-runs (fn (y) (compare y 0))
      xs
      (match xs
        ((Nil) (Nil))
        ((Cons x r)
          (group-go (fn (y) (compare y 0))
            (compare x 0)
            (Cons x (Nil))
            (Nil)
            r))))))

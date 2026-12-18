(namespace net.internal)
(def pieces
  (fn (step b)
    (match (step b)
      ((None) (Pair (Nil) b))
      ((Some (Pair x rest))
        (match (pieces step rest) ((Pair xs r) (Pair (Cons x xs) r)))))))

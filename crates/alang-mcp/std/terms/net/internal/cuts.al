(namespace net.internal)
(def cuts
  (fn (cut b)
    (match (cut b)
      ((None) (Pair (Nil) b))
      ((Some (Err u)) (Pair (Cons (None) (Nil)) b))
      ((Some (Ok (Pair x rest)))
        (match (cuts cut rest) ((Pair xs r) (Pair (Cons (Some x) xs) r)))))))

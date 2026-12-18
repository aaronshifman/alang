(namespace regex.internal)
(def put : (forall (a) (-> Int a (Tree a) (! [] (Tree a))))
  (fn (i x t)
    (match t
      ((TLeaf _) (TLeaf x))
      ((TNode mid l r)
        (if (< i mid) (TNode mid (put i x l) r) (TNode mid l (put i x r)))))))

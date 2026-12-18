(namespace regex.internal)
(def get : (forall (a) (-> Int (Tree a) (! [] a)))
  (fn (i t)
    (match t
      ((TLeaf x) x)
      ((TNode mid l r) (if (< i mid) (get i l) (get i r))))))

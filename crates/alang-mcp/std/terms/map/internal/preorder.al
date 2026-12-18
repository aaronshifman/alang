(namespace map.internal)
(def preorder
  (fn (m)
    (match m
      ((MapLeaf) (Nil))
      ((MapNode _ k _ l r) (Cons k (append (preorder l) (preorder r)))))))

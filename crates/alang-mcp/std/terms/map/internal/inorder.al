(namespace map.internal)
(def inorder
  (fn (m acc)
    (match m
      ((MapLeaf) acc)
      ((MapNode _ k _ l r) (inorder l (Cons k (inorder r acc)))))))

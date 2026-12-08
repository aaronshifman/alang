(namespace regex.internal)
(def build : (forall (a) (-> Int Int a (List a) (! [exn div] (Pair (Tree a) (List a))))) (fn (lo k d xs) (if (<= k 1) (match xs ((Cons x r) (Pair (TLeaf x) r)) ((Nil) (Pair (TLeaf d) xs))) (let ((h (/ k 2))) (match (build lo h d xs) ((Pair l r1) (match (build (+ lo h) (- k h) d r1) ((Pair r r2) (Pair (TNode (+ lo h) l r) r2)))))))))

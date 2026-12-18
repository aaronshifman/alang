(namespace regex.internal)
(spec get : (forall (a) (-> Int (Tree a) (! [] a)))
  (prop examples
    (fn ()
      (let ((t
              (TNode 2
                (TNode 1 (TLeaf 10) (TLeaf 11))
                (TNode 3 (TLeaf 12) (TLeaf 13)))))
        (eq (map (fn (i) (get i t)) (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Nil))))))
          (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Nil))))))))))

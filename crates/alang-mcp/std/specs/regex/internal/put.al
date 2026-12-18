(namespace regex.internal)
(spec put : (forall (a) (-> Int a (Tree a) (! [] (Tree a))))
  (prop examples
    (fn ()
      (let ((t
              (TNode 2
                (TNode 1 (TLeaf 10) (TLeaf 11))
                (TNode 3 (TLeaf 12) (TLeaf 13)))))
        (list.all (fn (x) x)
          (Cons
            (eq (put 1 7 t)
              (TNode 2
                (TNode 1 (TLeaf 10) (TLeaf 7))
                (TNode 3 (TLeaf 12) (TLeaf 13))))
            (Cons
              (eq (put 2 7 t)
                (TNode 2
                  (TNode 1 (TLeaf 10) (TLeaf 11))
                  (TNode 3 (TLeaf 7) (TLeaf 13))))
              (Cons
                (eq (put 0 7 t)
                  (TNode 2
                    (TNode 1 (TLeaf 7) (TLeaf 11))
                    (TNode 3 (TLeaf 12) (TLeaf 13))))
                (Cons
                  (eq (put 3 7 t)
                    (TNode 2
                      (TNode 1 (TLeaf 10) (TLeaf 11))
                      (TNode 3 (TLeaf 12) (TLeaf 7))))
                  (Cons (eq (put 0 7 (TLeaf 1)) (TLeaf 7)) (Nil))))))))))
  (prop replaces
    (fn (k i x)
      (let ((n (+ 1 (abs (% k 40)))))
        (let ((at (abs (% i n)))
              (t (match (build 0 n 0 (range 0 n)) ((Pair t _) t))))
          (eq (map (fn (j) (get j (put at x t))) (range 0 n))
            (map (fn (j) (if (eq j at) x j)) (range 0 n))))))))

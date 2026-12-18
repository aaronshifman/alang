(namespace regex.internal)
(spec build : (forall (a)
                (-> Int Int a (List a) (! [exn div] (Pair (Tree a) (List a)))))
  (prop examples
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq (build 0 1 0 (Cons 5 (Cons 6 (Nil))))
            (Pair (TLeaf 5) (Cons 6 (Nil))))
          (Cons (eq (build 0 1 0 (Nil)) (Pair (TLeaf 0) (Nil)))
            (Cons
              (eq (build 4 3 0 (Cons 5 (Cons 6 (Cons 7 (Nil)))))
                (Pair (TNode 5 (TLeaf 5) (TNode 6 (TLeaf 6) (TLeaf 7))) (Nil)))
              (Cons
                (eq (build 0 4 9 (Cons 5 (Nil)))
                  (Pair
                    (TNode 2
                      (TNode 1 (TLeaf 5) (TLeaf 9))
                      (TNode 3 (TLeaf 9) (TLeaf 9)))
                    (Nil)))
                (Nil))))))))
  (prop reads
    (fn (k xs)
      (let ((n (+ 1 (abs (% k 40)))))
        (match (build 0 n -1 xs)
          ((Pair t r)
            (if (eq r (drop n xs))
              (eq (map (fn (i) (get i t)) (range 0 n))
                (map (fn (i) (unwrap-or -1 (nth i xs))) (range 0 n)))
              false)))))))

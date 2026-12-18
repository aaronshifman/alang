(namespace regex.internal)
(spec visit : (-> Int (Tree Int) (! [exn] (Option (Tree Int))))
  (prop examples
    (fn ()
      (let ((t (TNode 1 (TLeaf 5) (TLeaf 1))))
        (list.all (fn (x) x)
          (Cons (eq (visit 0 t) (None))
            (Cons (eq (visit 1 t) (Some (TNode 1 (TLeaf 7) (TLeaf 1))))
              (Cons (eq (visit 2 t) (None))
                (Cons
                  (eq (visit 60 t)
                    (Some (TNode 1 (TLeaf 1152921504606846981) (TLeaf 1))))
                  (Cons
                    (eq (visit 61 t)
                      (Some (TNode 1 (TLeaf 2305843009213693957) (TLeaf 1))))
                    (Cons (eq (visit 62 t) (None))
                      (Cons
                        (eq (visit 63 t) (Some (TNode 1 (TLeaf 5) (TLeaf 3))))
                        (Cons
                          (eq (visit 123 t)
                            (Some
                              (TNode 1 (TLeaf 5) (TLeaf 2305843009213693953))))
                          (Cons
                            (eq (visit 61 (TLeaf 2305843009213693952)) (None))
                            (Cons
                              (eq (visit 62 (TNode 1 (TLeaf 1) (TLeaf 0)))
                                (Some (TNode 1 (TLeaf 1) (TLeaf 1))))
                              (Nil))))))))))))))))

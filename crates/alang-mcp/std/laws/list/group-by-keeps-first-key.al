(namespace list)
(law group-by-keeps-first-key
  (fn ()
    (let ((a (ref 0)) (b (ref 0)))
      (match (group-go (fn (r) r) a (Cons a (Nil)) (Nil) (Cons b (Nil)))
        ((Nil) false)
        ((Cons g _)
          (match g
            ((Pair k _) (let ((u (ref-set! 1 a))) (eq (ref-get k) 1)))))))))

(namespace array)
(spec array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit)))
  (prop every
    (fn (x xs y)
      (let ((a (of x xs)))
        (let ((u (array-fill y a)))
          (eq (array-to-list a) (map (fn (z) y) (Cons x xs)))))))
  (prop example
    (fn ()
      (let ((a (of 1 (Cons 2 (Cons 3 (Nil))))))
        (let ((u (array-fill 9 a)))
          (eq (array-to-list a) (Cons 9 (Cons 9 (Cons 9 (Nil))))))))))

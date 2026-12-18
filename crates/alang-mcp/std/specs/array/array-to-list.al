(namespace array)
(spec array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a))))
  (prop after-set
    (fn (x xs y)
      (let ((a (of x xs)))
        (let ((u (array-set! (length xs) y a)))
          (eq (array-to-list a)
            (append (take (length xs) (Cons x xs)) (Cons y (Nil))))))))
  (prop elements (fn (x xs) (eq (array-to-list (of x xs)) (Cons x xs))))
  (prop example
    (fn ()
      (eq (array-to-list (array-new 3 7)) (Cons 7 (Cons 7 (Cons 7 (Nil))))))))

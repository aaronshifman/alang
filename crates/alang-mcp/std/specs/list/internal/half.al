(namespace list.internal)
(spec half : (forall (a) (-> (List a) (! [] Int)))
  (prop doubles
    (fn (xs)
      (let ((h (half xs)) (n (length xs)))
        (if (eq (+ h h) n) true (eq (+ (+ h h) 1) n)))))
  (prop examples
    (fn ()
      (if (eq (half (Cons 1 (Nil))) 0)
        (eq (half (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil)))))) 2)
        false))))

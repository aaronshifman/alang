(namespace list)
(spec append : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (prop cons
    (fn (x xs ys) (eq (append (Cons x xs) ys) (Cons x (append xs ys)))))
  (prop example
    (fn ()
      (eq (append (Cons 1 (Cons 2 (Nil))) (Cons 3 (Nil)))
        (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
  (prop length-adds
    (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys)))))
  (prop nil (fn (ys) (eq (append (Nil) ys) ys)))
  (prop nil-right (fn (xs) (eq (append xs (Nil)) xs))))

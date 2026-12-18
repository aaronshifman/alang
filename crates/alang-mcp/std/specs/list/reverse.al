(namespace list)
(spec reverse : (forall (a) (-> (List a) (! [] (List a))))
  (prop cons
    (fn (x xs) (eq (reverse (Cons x xs)) (append (reverse xs) (Cons x (Nil))))))
  (prop example
    (fn ()
      (eq (reverse (Cons 1 (Cons 2 (Cons 3 (Nil)))))
        (Cons 3 (Cons 2 (Cons 1 (Nil)))))))
  (prop involutive (fn (xs) (eq (reverse (reverse xs)) xs)))
  (prop nil (fn () (eq (reverse (the (List Int) (Nil))) (Nil)))))

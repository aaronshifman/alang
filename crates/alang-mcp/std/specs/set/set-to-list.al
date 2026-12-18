(namespace set)
(spec set-to-list : (forall (a) (-> (Set a) (! [] (List a))))
  (prop example
    (fn ()
      (eq
        (set-to-list (set-from-list (Cons 3 (Cons 1 (Cons 3 (Cons 2 (Nil)))))))
        (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
  (prop model
    (fn (xs) (eq (set-to-list (set-from-list xs)) (sorted-dedup xs)))))

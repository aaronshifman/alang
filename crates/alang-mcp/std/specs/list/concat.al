(namespace list)
(spec concat : (forall (a) (-> (List (List a)) (! [] (List a))))
  (prop cons (fn (xs xss) (eq (concat (Cons xs xss)) (append xs (concat xss)))))
  (prop example
    (fn ()
      (eq
        (concat
          (Cons (Cons 1 (Nil))
            (Cons (Nil) (Cons (Cons 2 (Cons 3 (Nil))) (Nil)))))
        (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
  (prop nil (fn () (eq (concat (the (List (List Int)) (Nil))) (Nil)))))

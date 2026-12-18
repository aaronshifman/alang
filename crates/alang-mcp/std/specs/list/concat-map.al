(namespace list)
(spec concat-map : (forall (a b e)
                     (-> (-> a (! e (List b))) (List a) (! e (List b))))
  (prop example
    (fn ()
      (eq (concat-map (fn (x) (range 0 x)) (Cons 2 (Cons 0 (Cons 1 (Nil)))))
        (Cons 0 (Cons 1 (Cons 0 (Nil)))))))
  (prop is-concat-of-map
    (fn (xs)
      (eq (concat-map (fn (x) (Cons x (Cons (* x 2) (Nil)))) xs)
        (concat (map (fn (x) (Cons x (Cons (* x 2) (Nil)))) xs))))))

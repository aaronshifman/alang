(namespace list)
(spec zip-with : (forall (a b c e)
                   (-> (-> a b (! e c)) (List a) (List b) (! e (List c))))
  (prop example
    (fn ()
      (eq
        (zip-with (fn (x y) (- x y))
          (Cons 5 (Cons 7 (Nil)))
          (Cons 1 (Cons 2 (Cons 3 (Nil)))))
        (Cons 4 (Cons 5 (Nil))))))
  (prop is-map-of-zip
    (fn (xs ys)
      (eq (zip-with (fn (x y) (- x y)) xs ys)
        (map (fn (p) (match p ((Pair x y) (- x y)))) (zip xs ys))))))

(namespace list)
(spec intersperse : (forall (a) (-> a (List a) (! [] (List a))))
  (prop cons2
    (fn (x y r s)
      (eq (intersperse s (Cons x (Cons y r)))
        (Cons x (Cons s (intersperse s (Cons y r)))))))
  (prop length
    (fn (xs s)
      (eq (length (intersperse s xs))
        (match xs ((Nil) 0) ((Cons _ _) (- (* 2 (length xs)) 1))))))
  (prop nil (fn (s) (eq (intersperse s (the (List Int) (Nil))) (Nil))))
  (prop single (fn (x s) (eq (intersperse s (Cons x (Nil))) (Cons x (Nil))))))

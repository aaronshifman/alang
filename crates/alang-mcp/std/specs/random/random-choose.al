(namespace random)
(spec random-choose : (forall (a)
                        (-> (List a) Gen (! [exn] (Pair (Option a) Gen))))
  (prop member
    (fn (g x xs)
      (match (random-choose (Cons x xs) g)
        ((Pair (Some y) _) (any (fn (z) (eq z y)) (Cons x xs)))
        ((Pair (None) _) false))))
  (prop moves-on
    (fn (g x xs)
      (match (random-choose (Cons x xs) g) ((Pair _ h) (not (eq h g))))))
  (prop nil
    (fn (g)
      (match (random-choose (the (List Int) (Nil)) g)
        ((Pair o g2) (if (eq o (None)) (eq g2 g) false)))))
  (prop vector
    (fn ()
      (eq
        (random-choose (Cons 10 (Cons 20 (Cons 30 (Nil)))) (random-from-seed 3))
        (Pair (Some 20) (random-from-seed -3523014627193176562))))))

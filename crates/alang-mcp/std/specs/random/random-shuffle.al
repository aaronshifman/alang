(namespace random)
(spec random-shuffle : (forall (a)
                         (-> (List a) Gen (! [exn] (Pair (List a) Gen))))
  (prop one-draw-each
    (fn (g xs)
      (match (random-shuffle xs g)
        ((Pair _ h)
          (eq (- (state h) (state g)) (* (length xs) -3523014627193176565))))))
  (prop permutation
    (fn (g xs)
      (match (random-shuffle xs g) ((Pair ys _) (eq (sort ys) (sort xs))))))
  (prop vector
    (fn ()
      (match (random-shuffle (range 0 8) (random-from-seed 1))
        ((Pair ys _)
          (eq ys
            (Cons 5
              (Cons 1
                (Cons 6
                  (Cons 3 (Cons 2 (Cons 4 (Cons 7 (Cons 0 (Nil)))))))))))))))

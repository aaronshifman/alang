(namespace random)
(def random-choose : (forall (a)
                       (-> (List a) Gen (! [exn] (Pair (Option a) Gen))))
  (fn (xs g)
    (match xs
      ((Nil) (Pair (None) g))
      ((Cons _ _)
        (match (random-int 0 (- (length xs) 1) g)
          ((Pair i g2) (Pair (nth i xs) g2)))))))

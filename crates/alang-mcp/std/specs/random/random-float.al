(namespace random)
(spec random-float : (-> Gen (! [exn] (Pair Float Gen)))
  (prop in-unit
    (fn (g)
      (match (random-float g) ((Pair x _) (if (<=. 0.0 x) (<. x 1.0) false)))))
  (prop on-grid
    (fn (g)
      (match (random-float g)
        ((Pair x _)
          (let ((y (*. x 9007199254740992.0)))
            (eq (int->float (float->int y)) y))))))
  (prop vector
    (fn ()
      (match (random-float (random-from-seed 0))
        ((Pair x g)
          (if (eq x 0.5911897341980794)
            (match (random-float g) ((Pair y _) (eq y 0.11899029095837987)))
            false))))))

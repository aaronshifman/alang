(namespace random.internal)
(spec next : (-> Gen (! [exn] (Pair Int Gen)))
  (prop steps-by-gamma
    (fn (g)
      (match (next g)
        ((Pair _ h) (eq (- (state h) (state g)) -3523014627193176565)))))
  (prop vector
    (fn ()
      (eq (next (random-from-seed 0))
        (Pair -3770609173976601753 (random-from-seed -3523014627193176565))))))

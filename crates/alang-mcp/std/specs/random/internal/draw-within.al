(namespace random.internal)
(spec draw-within : (-> Gen Int Int (! [exn] (Pair Int Gen)))
  (prop at-hi
    (fn ()
      (if (match (draw-within (random-from-seed 1)
                   -4611686018427387904
                   3979477524527301989)
            ((Pair x _) (eq x 3979477524527301989)))
        (match (draw-within (random-from-seed 1)
                 -4611686018427387904
                 3979477524527301988)
          ((Pair x _) (eq x -2284564543842837636)))
        false)))
  (prop at-lo
    (fn ()
      (if (eq
            (draw-within (random-from-seed 0)
              -3770609173976601753
              4611686018427387903)
            (Pair -3770609173976601753 (random-from-seed -3523014627193176565)))
        (match (draw-within (random-from-seed 0)
                 -3770609173976601752
                 4611686018427387903)
          ((Pair x _) (eq x 1097491722282735498)))
        false)))
  (prop in-range
    (fn (g a)
      (let ((lo (- 0 (bit-and a 4611686018427387903))))
        (match (draw-within g lo (+ lo 4611686018427387903))
          ((Pair x _)
            (if (<= lo x) (<= x (+ lo 4611686018427387903)) false)))))))

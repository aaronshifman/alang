(namespace random)
(spec random-bool : (-> Gen (! [exn] (Pair Bool Gen)))
  (prop minus-one-draw
    (fn ()
      (match (random-bool (random-from-seed 2848644961086802187))
        ((Pair b _) b))))
  (prop vector
    (fn ()
      (eq (draws random-bool (random-from-seed 0) 4)
        (Cons true (Cons false (Cons false (Cons false (Nil))))))))
  (prop vector-1000
    (fn ()
      (let ((n
              (length
                (filter (fn (b) b)
                  (draws random-bool (random-from-seed 7) 1000)))))
        (eq n 468))))
  (prop zero-draw
    (fn ()
      (match (random-bool (random-from-seed 3523014627193176565))
        ((Pair b _) (not b))))))

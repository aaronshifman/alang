(namespace random)
(spec random-from-seed : (-> Int (! [] Gen))
  (prop seed-0
    (fn ()
      (eq (ints (random-from-seed 0) 4)
        (Cons -3770609173976601753
          (Cons 1097491722282735498
            (Cons 2562381205351989919 (Cons 916244348587400354 (Nil))))))))
  (prop seed-1
    (fn ()
      (eq (ints (random-from-seed 1) 4)
        (Cons 3979477524527301989
          (Cons -2284564543842837636
            (Cons 519671533888935843 (Cons 15007075787069225 (Nil))))))))
  (prop seed-42
    (fn ()
      (eq (ints (random-from-seed 42) 4)
        (Cons 2250502375109241728
          (Cons -1188225225203281150
            (Cons 1685061366284591978 (Cons 1222792136034574626 (Nil))))))))
  (prop seed-minus-1
    (fn ()
      (eq (ints (random-from-seed -1) 4)
        (Cons -1076267828525472041
          (Cons 1517046713075839355
            (Cons -3729580412784137833 (Cons 4533873169916685415 (Nil))))))))
  (prop seeds-differ
    (fn (s)
      (not
        (eq (ints (random-from-seed s) 1)
          (ints (random-from-seed (+ s 1)) 1))))))

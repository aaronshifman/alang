(namespace random)
(spec random-split : (-> Gen (! [exn] (Pair Gen Gen)))
  (prop halves-differ
    (fn (g)
      (match (random-split g) ((Pair l r) (not (eq (ints l 4) (ints r 4)))))))
  (prop vector
    (fn ()
      (match (random-split (random-from-seed 42))
        ((Pair l r)
          (if (eq (ints l 2)
                (Cons 2961275550508151346 (Cons -2720037558160454624 (Nil))))
            (eq (ints r 2)
              (Cons -4343290088784473352 (Cons 4300050658072484965 (Nil))))
            false))))))

(namespace queue)
(spec peek-back : (forall (a) (-> (Queue a) (! [] (Option a))))
  (prop after-back-pushes
    (fn (xs ys)
      (let ((q (fold pushed-back (queue-from-list xs) ys)))
        (eq (peek-back q) (last (append xs ys))))))
  (prop empty (fn () (eq (peek-back (the (Queue Int) queue-empty)) (None))))
  (prop is-pop
    (fn (xs ys zs)
      (let ((q (built xs ys zs)))
        (eq (peek-back q)
          (option-map (fn (p) (match p ((Pair x _) x))) (pop-back q))))))
  (prop model
    (fn (xs ys)
      (eq (peek-back (fold pushed-front (queue-from-list xs) ys))
        (last (append (reverse ys) xs))))))

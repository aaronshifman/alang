(namespace queue)
(spec peek-front : (forall (a) (-> (Queue a) (! [] (Option a))))
  (prop empty (fn () (eq (peek-front (the (Queue Int) queue-empty)) (None))))
  (prop is-pop
    (fn (xs ys zs)
      (let ((q (built xs ys zs)))
        (eq (peek-front q)
          (option-map (fn (p) (match p ((Pair x _) x))) (pop-front q))))))
  (prop model
    (fn (xs ys)
      (eq (peek-front (fold pushed-back (queue-from-list xs) ys))
        (match (append xs ys) ((Nil) (None)) ((Cons x _) (Some x)))))))

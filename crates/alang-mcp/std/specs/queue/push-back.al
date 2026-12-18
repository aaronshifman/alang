(namespace queue)
(spec push-back : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (prop in-place
    (fn (xs ys zs x)
      (let ((q (built xs ys zs)))
        (match (parts q)
          ((Pair f r)
            (if (balanced (length f) (+ (length r) 1))
              (eq (parts (push-back x q)) (Pair f (Cons x r)))
              true))))))
  (prop model
    (fn (xs x)
      (eq (queue-to-list (push-back x (queue-from-list xs)))
        (append xs (Cons x (Nil))))))
  (prop valid (fn (xs ys zs x) (valid (push-back x (built xs ys zs)))))
  (prop valid-after-pushes
    (fn (q xs) (valid (fold (fn (p x) (push-back x p)) q xs)))))

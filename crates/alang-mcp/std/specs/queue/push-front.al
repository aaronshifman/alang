(namespace queue)
(spec push-front : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (prop in-place
    (fn (xs ys zs x)
      (let ((q (built xs ys zs)))
        (match (parts q)
          ((Pair f r)
            (if (balanced (+ (length f) 1) (length r))
              (eq (parts (push-front x q)) (Pair (Cons x f) r))
              true))))))
  (prop model
    (fn (xs x)
      (eq (queue-to-list (push-front x (queue-from-list xs))) (Cons x xs))))
  (prop valid (fn (xs ys zs x) (valid (push-front x (built xs ys zs)))))
  (prop valid-after-pushes
    (fn (q xs) (valid (fold (fn (p x) (push-front x p)) q xs)))))

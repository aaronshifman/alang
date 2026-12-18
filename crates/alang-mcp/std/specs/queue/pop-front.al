(namespace queue)
(spec pop-front : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (prop after-back-pushes
    (fn (xs ys)
      (eq (viewed (pop-front (fold pushed-back (queue-from-list xs) ys)))
        (match (append xs ys) ((Nil) (None)) ((Cons x r) (Some (Pair x r)))))))
  (prop in-place
    (fn (xs ys zs)
      (let ((q (built xs ys zs)))
        (match (parts q)
          ((Pair f r)
            (match f
              ((Nil) true)
              ((Cons _ f2)
                (if (balanced (length f2) (length r))
                  (eq
                    (option-map (fn (p) (match p ((Pair _ q2) (parts q2))))
                      (pop-front q))
                    (Some (Pair f2 r)))
                  true))))))))
  (prop model
    (fn (xs)
      (eq (viewed (pop-front (queue-from-list xs)))
        (match xs ((Nil) (None)) ((Cons x r) (Some (Pair x r)))))))
  (prop valid
    (fn (xs ys zs)
      (match (pop-front (built xs ys zs))
        ((None) true)
        ((Some (Pair _ q2)) (valid q2)))))
  (prop valid-after-back-pushes
    (fn (xs ys)
      (match (pop-front (fold pushed-back (queue-from-list xs) ys))
        ((None) true)
        ((Some (Pair _ q2)) (valid q2))))))

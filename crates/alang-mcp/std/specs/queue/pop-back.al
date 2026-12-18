(namespace queue)
(spec pop-back : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (prop after-front-pushes
    (fn (xs ys)
      (eq (viewed (pop-back (fold pushed-front (queue-from-list xs) ys)))
        (match (reverse (append (reverse ys) xs))
          ((Nil) (None))
          ((Cons x r) (Some (Pair x (reverse r))))))))
  (prop in-place
    (fn (xs ys zs)
      (let ((q (built xs ys zs)))
        (match (parts q)
          ((Pair f r)
            (match r
              ((Nil) true)
              ((Cons _ r2)
                (if (balanced (length f) (length r2))
                  (eq
                    (option-map (fn (p) (match p ((Pair _ q2) (parts q2))))
                      (pop-back q))
                    (Some (Pair f r2)))
                  true))))))))
  (prop model
    (fn (xs)
      (eq (viewed (pop-back (queue-from-list xs)))
        (match (reverse xs)
          ((Nil) (None))
          ((Cons x r) (Some (Pair x (reverse r))))))))
  (prop valid
    (fn (xs ys zs)
      (match (pop-back (built xs ys zs))
        ((None) true)
        ((Some (Pair _ q2)) (valid q2)))))
  (prop valid-after-front-pushes
    (fn (xs ys)
      (match (pop-back (fold pushed-front (queue-from-list xs) ys))
        ((None) true)
        ((Some (Pair _ q2)) (valid q2))))))

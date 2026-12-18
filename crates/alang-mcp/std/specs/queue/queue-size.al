(namespace queue)
(spec queue-size : (forall (a) (-> (Queue a) (! [] Int)))
  (prop after-pops
    (fn (xs ys zs)
      (let ((q (built xs ys zs)) (n (length (queue-to-list (built xs ys zs)))))
        (match (pop-front q)
          ((None) (eq (queue-size q) 0))
          ((Some (Pair _ p))
            (match (pop-back p)
              ((None) (eq (queue-size p) (- n 1)))
              ((Some (Pair _ p2)) (eq (queue-size p2) (- n 2)))))))))
  (prop mixed
    (fn (xs ys zs)
      (eq (queue-size (built xs ys zs))
        (+ (length xs) (+ (length ys) (length zs))))))
  (prop model
    (fn (xs ys)
      (eq (queue-size (fold pushed-back (queue-from-list xs) ys))
        (+ (length xs) (length ys))))))

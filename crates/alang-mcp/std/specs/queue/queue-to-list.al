(namespace queue)
(spec queue-to-list : (forall (a) (-> (Queue a) (! [] (List a))))
  (prop after-back-pushes
    (fn (xs ys)
      (eq (queue-to-list (fold pushed-back (queue-from-list xs) ys))
        (append xs ys))))
  (prop after-pushes
    (fn (xs ys)
      (eq (queue-to-list (fold pushed-front (queue-from-list xs) ys))
        (append (reverse ys) xs)))))

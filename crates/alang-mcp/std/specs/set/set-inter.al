(namespace set)
(spec set-inter : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small
    (fn (xs ys)
      (let ((xs (small xs)) (ys (small ys)))
        (agrees (set-inter (set-from-list xs) (set-from-list ys))
          (filter (fn (x) (member x ys)) (sorted-dedup xs)))))))

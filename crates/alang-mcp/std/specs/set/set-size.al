(namespace set)
(spec set-size : (forall (a) (-> (Set a) (! [] Int)))
  (prop small
    (fn (xs)
      (let ((xs (small xs)))
        (eq (set-size (set-from-list xs)) (length (sorted-dedup xs)))))))

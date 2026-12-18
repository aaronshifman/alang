(namespace set)
(spec set-union : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small
    (fn (xs ys)
      (let ((xs (small xs)) (ys (small ys)))
        (agrees (set-union (set-from-list xs) (set-from-list ys))
          (sorted-dedup (append xs ys)))))))

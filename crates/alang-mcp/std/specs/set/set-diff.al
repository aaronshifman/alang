(namespace set)
(spec set-diff : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (prop small
    (fn (xs ys)
      (let ((xs (small xs)) (ys (small ys)))
        (agrees (set-diff (set-from-list xs) (set-from-list ys))
          (filter (fn (x) (not (member x ys))) (sorted-dedup xs)))))))

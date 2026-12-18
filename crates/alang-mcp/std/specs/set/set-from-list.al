(namespace set)
(spec set-from-list : (forall (a) (-> (List a) (! [] (Set a))))
  (prop small
    (fn (xs)
      (let ((xs (small xs))) (agrees (set-from-list xs) (sorted-dedup xs))))))

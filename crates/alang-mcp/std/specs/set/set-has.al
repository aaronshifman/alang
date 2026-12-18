(namespace set)
(spec set-has : (forall (a) (-> a (Set a) (! [] Bool)))
  (prop small
    (fn (xs x)
      (let ((xs (small xs)) (x (% x 5)))
        (eq (set-has x (set-from-list xs)) (member x xs))))))

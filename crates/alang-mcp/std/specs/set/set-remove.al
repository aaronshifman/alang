(namespace set)
(spec set-remove : (forall (a) (-> a (Set a) (! [] (Set a))))
  (prop present
    (fn (xs x ys)
      (let ((zs (append xs (Cons x ys))))
        (agrees (set-remove x (set-from-list zs))
          (filter (fn (y) (not (eq (compare y x) 0))) (sorted-dedup zs)))))))

(namespace set)
(spec set-remove : (forall (a) (-> (Set a) a (! [] (Set a)))) (prop present (fn (xs x ys) (let ((zs (append xs (Cons x ys)))) (agrees (set-remove (set-from-list zs) x) (filter (fn (y) (not (eq (compare y x) 0))) (sorted-dedup zs)))))))

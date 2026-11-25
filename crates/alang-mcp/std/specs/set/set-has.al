(namespace set)
(spec set-has : (forall (a) (-> (Set a) a (! [] Bool))) (prop small (fn (xs x) (let ((xs (small xs)) (x (% x 5))) (eq (set-has (set-from-list xs) x) (member x xs))))))

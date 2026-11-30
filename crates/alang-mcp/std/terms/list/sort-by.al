(namespace list)
(def sort-by : (forall (a k e) (-> (-> a (! e k)) (List a) (! e (List a)))) (fn (key xs) (map (fn (p) (match p ((Pair _ x) x))) (merge-sort (map (fn (x) (Pair (key x) x)) xs)))))

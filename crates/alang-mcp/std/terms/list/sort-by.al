(namespace list)
(def sort-by (fn (key xs) (map (fn (p) (match p ((Pair _ x) x))) (merge-sort (map (fn (x) (Pair (key x) x)) xs)))))

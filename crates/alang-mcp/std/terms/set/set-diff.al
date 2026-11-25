(namespace set)
(def set-diff (fn (a b) (match b ((SetOf mb) (map-fold (fn (acc x _) (set-remove acc x)) a mb)))))

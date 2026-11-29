(namespace set)
(def set-union (fn (a b) (match b ((SetOf mb) (map-fold (fn (acc x _) (set-add x acc)) a mb)))))

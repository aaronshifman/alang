(namespace set)
(def set-remove (fn (s x) (match s ((SetOf m) (SetOf (map-remove m x))))))

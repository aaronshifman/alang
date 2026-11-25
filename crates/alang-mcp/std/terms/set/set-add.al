(namespace set)
(def set-add (fn (s x) (match s ((SetOf m) (SetOf (map-put m x unit))))))

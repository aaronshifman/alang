(namespace set)
(def set-remove (fn (x s) (match s ((SetOf m) (SetOf (map-remove x m))))))

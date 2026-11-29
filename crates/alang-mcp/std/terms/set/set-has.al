(namespace set)
(def set-has (fn (x s) (match s ((SetOf m) (map-has x m)))))

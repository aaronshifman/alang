(namespace set)
(def set-has (fn (s x) (match s ((SetOf m) (map-has m x)))))

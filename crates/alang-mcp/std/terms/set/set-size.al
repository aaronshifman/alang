(namespace set)
(def set-size (fn (s) (match s ((SetOf m) (map-size m)))))

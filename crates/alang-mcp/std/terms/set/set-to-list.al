(namespace set)
(def set-to-list (fn (s) (match s ((SetOf m) (map-keys m)))))

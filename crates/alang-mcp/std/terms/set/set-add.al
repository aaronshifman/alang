(namespace set)
(def set-add (fn (x s) (match s ((SetOf m) (SetOf (map-put x unit m))))))

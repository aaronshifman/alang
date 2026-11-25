(namespace set)
(def set-inter (fn (a b) (match a ((SetOf ma) (map-fold (fn (acc x _) (if (set-has b x) (set-add acc x) acc)) set-empty ma)))))

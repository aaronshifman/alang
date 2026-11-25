(namespace string)
(def repeat (fn (s n) (join (map (fn (_) s) (range 0 n)) "")))

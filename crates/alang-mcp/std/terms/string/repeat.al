(namespace string)
(def repeat (fn (n s) (join "" (map (fn (_) s) (range 0 n)))))

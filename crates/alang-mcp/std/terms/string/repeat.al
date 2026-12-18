(namespace string)
(def repeat : (-> Int String (! [] String))
  (fn (n s) (join "" (map (fn (_) s) (range 0 n)))))

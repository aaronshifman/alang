(namespace fmt.internal)
(def pow10 : (-> Int (! [] Int))
  (fn (k) (fold (fn (acc _) (* acc 10)) 1 (range 0 k))))

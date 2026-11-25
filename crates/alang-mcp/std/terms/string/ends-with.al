(namespace string)
(def ends-with (fn (s suffix) (prefix? (reverse (chars suffix)) (reverse (chars s)))))

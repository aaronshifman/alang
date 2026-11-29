(namespace string)
(def ends-with (fn (suffix s) (prefix? (reverse (chars suffix)) (reverse (chars s)))))

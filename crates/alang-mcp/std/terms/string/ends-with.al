(namespace string)
(def ends-with (fn (s suffix) (let ((p (reverse (chars suffix)))) (eq (take (reverse (chars s)) (length p)) p))))

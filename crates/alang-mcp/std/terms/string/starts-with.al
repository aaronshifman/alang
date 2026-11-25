(namespace string)
(def starts-with (fn (s prefix) (let ((p (chars prefix))) (eq (take (chars s) (length p)) p))))

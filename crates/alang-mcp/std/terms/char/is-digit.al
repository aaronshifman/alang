(namespace char)
(def is-digit (fn (c) (let ((n (char->int c))) (if (>= n 48) (<= n 57) false))))

(namespace char)
(def is-upper (fn (c) (let ((n (char->int c))) (if (>= n 65) (<= n 90) false))))

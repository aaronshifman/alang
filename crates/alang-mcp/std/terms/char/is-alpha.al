(namespace char)
(def is-alpha : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c))) (if (>= n 97) (<= n 122) (if (>= n 65) (<= n 90) false)))))

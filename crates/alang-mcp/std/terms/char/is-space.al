(namespace char)
(def is-space : (-> Char (! [] Bool)) (fn (c) (let ((n (char->int c))) (if (eq n 32) true (if (>= n 9) (<= n 13) false)))))

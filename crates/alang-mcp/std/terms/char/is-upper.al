(namespace char)
(def is-upper : (-> Char (! [] Bool))
  (fn (c) (let ((n (char->int c))) (if (>= n 65) (<= n 90) false))))

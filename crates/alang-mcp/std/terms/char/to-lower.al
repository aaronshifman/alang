(namespace char)
(def to-lower (fn (c) (let ((n (char->int c))) (if (>= n 65) (if (<= n 90) (int->char (+ n 32)) c) c))))

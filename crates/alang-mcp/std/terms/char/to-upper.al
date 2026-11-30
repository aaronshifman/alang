(namespace char)
(def to-upper : (-> Char (! [exn] Char)) (fn (c) (let ((n (char->int c))) (if (>= n 97) (if (<= n 122) (int->char (- n 32)) c) c))))

(namespace net)
(def reader-rest (fn (r) (match r ((NetReader c buf) (let ((b (ref-get buf))) (let ((u (ref-set! buf #x""))) b))))))

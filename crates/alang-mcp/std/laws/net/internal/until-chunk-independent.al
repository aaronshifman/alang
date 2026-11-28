(namespace net.internal)
(law until-chunk-independent (fn (nss) (let ((chunks (map sample nss)) (step (fn (b) (split-until b #x"0d0a")))) (eq (pieces step (concat chunks)) (feed step chunks)))))

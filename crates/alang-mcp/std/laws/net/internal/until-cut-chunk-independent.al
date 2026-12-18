(namespace net.internal)
(law until-cut-chunk-independent
  (fn (k nss)
    (let ((chunks (map sample nss)) (m (below k 8)))
      (eq (cuts (fn (b) (until-cut b #x"0d0a" m 0)) (concat chunks))
        (feed-cuts (fn (b) (until-cut b #x"0d0a" m 0)) chunks)))))

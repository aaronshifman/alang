(namespace net.internal)
(law line-cut-chunk-independent
  (fn (k nss)
    (let ((chunks (map sample nss)) (m (below k 8)))
      (eq (cuts (fn (b) (line-cut b m 0)) (concat chunks))
        (feed-cuts (fn (b) (line-cut b m 0)) chunks)))))

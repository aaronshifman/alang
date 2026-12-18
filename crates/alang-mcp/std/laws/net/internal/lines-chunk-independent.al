(namespace net.internal)
(law lines-chunk-independent
  (fn (nss)
    (let ((chunks (map sample nss)))
      (eq (pieces split-line (concat chunks)) (feed split-line chunks)))))

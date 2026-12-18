(namespace http)
(spec req-raw-query : (-> ServerRequest (! [] String))
  (prop field
    (fn (r)
      (match r ((SrvRequest _ _ x _ _ _ _ _ _) (eq (req-raw-query r) x))))))

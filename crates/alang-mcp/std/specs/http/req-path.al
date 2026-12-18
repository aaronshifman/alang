(namespace http)
(spec req-path : (-> ServerRequest (! [] String))
  (prop field
    (fn (r) (match r ((SrvRequest _ x _ _ _ _ _ _ _) (eq (req-path r) x))))))

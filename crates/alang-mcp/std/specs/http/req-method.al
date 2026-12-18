(namespace http)
(spec req-method : (-> ServerRequest (! [] String))
  (prop field
    (fn (r) (match r ((SrvRequest x _ _ _ _ _ _ _ _) (eq (req-method r) x))))))

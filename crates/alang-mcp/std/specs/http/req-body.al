(namespace http)
(spec req-body : (-> ServerRequest (! [] Bytes))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ _ _ x _ _ _) (eq (req-body r) x))))))

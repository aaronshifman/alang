(namespace http)
(spec req-version : (-> ServerRequest (! [] Int))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ _ _ _ _ x _) (eq (req-version r) x))))))

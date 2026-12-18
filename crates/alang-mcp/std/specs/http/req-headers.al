(namespace http)
(spec req-headers : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ _ x _ _ _ _) (eq (req-headers r) x))))))

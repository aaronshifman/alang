(namespace http)
(spec req-params : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ _ _ _ _ _ x) (eq (req-params r) x))))))

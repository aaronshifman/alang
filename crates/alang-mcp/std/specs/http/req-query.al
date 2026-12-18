(namespace http)
(spec req-query : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ x _ _ _ _ _) (eq (req-query r) x))))))

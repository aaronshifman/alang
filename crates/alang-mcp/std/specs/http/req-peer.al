(namespace http)
(spec req-peer : (-> ServerRequest (! [] (Pair String Int)))
  (prop field
    (fn (r) (match r ((SrvRequest _ _ _ _ _ _ x _ _) (eq (req-peer r) x))))))

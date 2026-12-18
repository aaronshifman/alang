(namespace http)
(spec server-defaults : ServerOpts
  (prop examples
    (fn () (eq server-defaults (ServerOpts 16384 16777216 30000 5000 1024)))))

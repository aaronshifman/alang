(namespace net)
(spec reader : (-> Stream (! [st] Reader))
  (prop no-stream-without-io (fn () true)))

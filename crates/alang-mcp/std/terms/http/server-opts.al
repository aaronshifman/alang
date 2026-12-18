(namespace http)
(def server-opts : (-> Int Int Int Int Int (! [] ServerOpts))
  (fn (max-head max-body request-timeout idle-timeout max-connections)
    (ServerOpts max-head
      max-body
      request-timeout
      idle-timeout
      (max 1 max-connections))))

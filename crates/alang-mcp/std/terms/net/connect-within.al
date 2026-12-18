(namespace net)
(def connect-within : (-> Int
                        String
                        Int
                        (! [io exn async] (Option (Result Conn NetError))))
  (fn (ms host port) (timeout ms (fn () (tcp-connect host port)))))

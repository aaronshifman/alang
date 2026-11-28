(namespace net)
(def connect-within (fn (ms host port) (timeout ms (fn () (tcp-connect host port)))))

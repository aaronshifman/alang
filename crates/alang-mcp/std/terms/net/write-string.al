(namespace net)
(def write-string : (-> String Conn (! [io exn] (Result Unit NetError))) (fn (s c) (tcp-write (string->bytes s) c)))

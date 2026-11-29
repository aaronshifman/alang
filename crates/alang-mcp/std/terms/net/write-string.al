(namespace net)
(def write-string (fn (c s) (tcp-write (string->bytes s) c)))

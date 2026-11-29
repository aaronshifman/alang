(namespace net)
(def write-string (fn (s c) (tcp-write (string->bytes s) c)))

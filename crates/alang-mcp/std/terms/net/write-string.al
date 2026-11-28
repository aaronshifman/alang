(namespace net)
(def write-string (fn (c s) (tcp-write c (string->bytes s))))

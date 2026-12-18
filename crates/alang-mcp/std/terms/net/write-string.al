(namespace net)
(def write-string : (-> String Stream (! [io exn] (Result Unit NetError)))
  (fn (text s) (stream-write (string->bytes text) s)))

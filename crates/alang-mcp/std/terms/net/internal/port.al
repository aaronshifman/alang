(namespace net.internal)
(def port
  (fn (s)
    (match (chars s)
      ((Nil) (None))
      (cs
        (if (all is-digit cs)
          (match (to-int s)
            ((Some n) (if (<= n 65535) (Some n) (None)))
            ((None) (None)))
          (None))))))

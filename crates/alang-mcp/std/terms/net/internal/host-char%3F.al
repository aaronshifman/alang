(namespace net.internal)
(def host-char?
  (fn (c)
    (let ((k (char->int c)))
      (if (<= k 32)
        false
        (if (eq k 127) false (if (eq c #\[) false (not (eq c #\]))))))))

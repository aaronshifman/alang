(namespace net.internal)
(def as-host
  (fn (s)
    (let ((h (from-chars (map (fn (c) (if (host-char? c) c #\x)) (chars s)))))
      (if (eq h "") "h" h))))

(namespace bytes)
(spec to-hex : (-> Bytes (! [exn] String))
  (prop appends
    (fn (a b)
      (eq (to-hex (bytes-append a b)) (string-append (to-hex a) (to-hex b)))))
  (prop empty (fn () (eq (to-hex #x"") "")))
  (prop every-byte (fn () (eq (from-hex (to-hex table)) (Some table))))
  (prop example (fn () (eq (to-hex #x"00ff10a5") "00ff10a5")))
  (prop length (fn (b) (eq (string-length (to-hex b)) (* 2 (bytes-length b))))))

(namespace regex.internal)
(def hex : (-> Int (! [exn] String))
  (fn (c)
    (from-chars
      (map (fn (p) (string-char-at (% (/ c p) 16) "0123456789abcdef"))
        (Cons 1048576
          (Cons 65536 (Cons 4096 (Cons 256 (Cons 16 (Cons 1 (Nil)))))))))))

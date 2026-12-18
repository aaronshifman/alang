(namespace string)
(spec pad-left : (-> Int Char String (! [exn] String))
  (prop count
    (fn (s xs c)
      (let ((w (length xs)) (n (length (chars s))))
        (eq (length (chars (pad-left w c s))) (if (< n w) w n)))))
  (prop examples
    (fn ()
      (if (eq (pad-left 3 #\0 "7") "007")
        (if (eq (pad-left 3 #\· "é") "··é")
          (eq (pad-left 2 #\0 "abc") "abc")
          false)
        false)))
  (prop fill
    (fn (s xs c)
      (let ((p (chars (pad-left (length xs) c s))))
        (all (fn (d) (eq d c)) (take (- (length p) (length (chars s))) p)))))
  (prop suffix (fn (s xs c) (ends-with s (pad-left (length xs) c s))))
  (prop wide-enough
    (fn (s n c) (if (<= n (length (chars s))) (eq (pad-left n c s) s) true))))

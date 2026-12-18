(namespace string)
(spec pad-right : (-> Int Char String (! [exn] String))
  (prop count
    (fn (s xs c)
      (let ((w (length xs)) (n (length (chars s))))
        (eq (length (chars (pad-right w c s))) (if (< n w) w n)))))
  (prop examples
    (fn ()
      (if (eq (pad-right 4 #\. "ab") "ab..")
        (if (eq (pad-right 3 #\. "é") "é..")
          (eq (pad-right 2 #\. "abc") "abc")
          false)
        false)))
  (prop fill
    (fn (s xs c)
      (all (fn (d) (eq d c))
        (drop (length (chars s)) (chars (pad-right (length xs) c s))))))
  (prop prefix (fn (s xs c) (starts-with s (pad-right (length xs) c s))))
  (prop wide-enough
    (fn (s n c) (if (<= n (length (chars s))) (eq (pad-right n c s) s) true))))

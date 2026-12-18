(namespace regex.internal)
(def find-at : (-> Regex String Int Bool (! [exn] (Option (List Int))))
  (fn (re s start pw)
    (match re
      ((RegexOf _ g _ prog none anch)
        (let ((n (string-length s)))
          (if (> start n)
            (None)
            (search prog
              none
              (map (fn (_) -1) (range 0 (* 2 (+ g 1))))
              s
              n
              anch
              start
              pw
              (at s n start)
              true
              (Run (Nil) none)
              (None))))))))

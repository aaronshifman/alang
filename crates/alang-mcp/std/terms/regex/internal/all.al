(namespace regex.internal)
(def all : (-> Regex
             String
             Bytes
             Int
             Int
             Bool
             Bool
             (List Match)
             (! [exn div] (List Match)))
  (fn (re s b n start pw adjacent acc)
    (match (match re
             ((RegexOf _ _ names _ _ _)
               (option-bind (fn (caps) (to-match s names caps))
                 (find-at re s start pw))))
      ((None) (reverse acc))
      ((Some m)
        (if (eq (match-end m) start)
          (let ((c (at s n start)))
            (all re
              s
              b
              n
              (+ start (width c))
              (word? c)
              false
              (if adjacent acc (Cons m acc))))
          (all re
            s
            b
            n
            (match-end m)
            (word? (bytes-get (- (match-end m) 1) b))
            true
            (Cons m acc)))))))

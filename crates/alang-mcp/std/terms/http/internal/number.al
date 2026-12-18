(namespace http.internal)
(def number
  (fn (base s room)
    (if (eq s "")
      (None)
      (fold
        (fn (acc c)
          (match (digit base c)
            ((None) (None))
            ((Some x)
              (match acc
                ((Some (Some v))
                  (Some
                    (if (> v (/ room base))
                      (None)
                      (let ((w (* v base)))
                        (if (> x (- room w)) (None) (Some (+ w x)))))))
                (_ acc)))))
        (Some (Some 0))
        (chars s)))))

(namespace http.internal)
(def value-model
  (fn (base s room)
    (let ((v
            (fold (fn (acc c) (+ (* acc base) (unwrap-or 0 (digit base c))))
              0
              (chars s))))
      (if (> v room) (None) (Some v)))))

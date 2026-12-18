(namespace string.internal)
(def lines-model
  (fn (s)
    (let ((without-final-empty
            (fn (rev) (match rev ((Cons "" before) before) (_ rev)))))
      (map
        (fn (l)
          (if (ends-with "\r" l) (substring 0 (- (string-length l) 1) l) l))
        (reverse (without-final-empty (reverse (split "\n" s))))))))

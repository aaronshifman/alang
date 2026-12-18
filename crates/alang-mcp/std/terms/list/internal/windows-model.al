(namespace list.internal)
(def windows-model
  (fn (n xs)
    (if (< n 1)
      (Nil)
      (map (fn (i) (take n (drop i xs))) (range 0 (+ (- (length xs) n) 1))))))

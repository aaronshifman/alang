(namespace regex.internal)
(def in-class? : (-> Bool (List (Pair Int Int)) Int (! [] Bool))
  (fn (neg rs c)
    (let ((hit
            (any (fn (p) (match p ((Pair a b) (if (>= c a) (<= c b) false))))
              rs)))
      (if neg (not hit) hit))))

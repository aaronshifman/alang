(namespace geo)
(data Shape (Circle Int) (Rect Int Int) (Square Int))
(def area : (-> Shape Int)
  (fn (s)
    (match s
      ((Circle r) (* 3 (* r r)))
      ((Rect w h) (* w h))
      ((Square a) (* a a)))))
(def perimeter : (-> Shape Int)
  (fn (s)
    (match s
      ((Circle r) (* 6 r))
      ((Rect w h) (* 2 (+ w h)))
      ((Square a) (* 4 a)))))
